-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupDiagCol.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupDiagCol.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupDiagCol.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupDiag

/-!
# Diagonal rows of a chain of copies spaced by `v - e`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`): the diagonals of `G = V_B ∘_ω E` for a column `V_B`.

The copies of `E` are spaced by `v' = v - e = (p', p' + q)` with `p' = p - 1`.  On the content
`K = J q + a`, `J = min (B - 1) (K / q)`, the union has the rows
`[lo a + J p', hi a + J p' + [1 ≤ J ∧ a < σ]]`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold

/-- First row of the column chain at content `K`. -/
def chainLo' (q B p' : ℤ) (lo : ℤ → ℤ) (K : ℤ) : ℤ :=
  lo (K - chainIdx q B K * q) + chainIdx q B K * p'

/-- Last row of the column chain at content `K`. -/
def chainHi' (q B σ p' : ℤ) (hi : ℤ → ℤ) (K : ℤ) : ℤ :=
  hi (K - chainIdx q B K * q) + chainIdx q B K * p' +
    (if 1 ≤ chainIdx q B K ∧ K - chainIdx q B K * q < σ then 1 else 0)

variable {q w τ σ p p' : ℤ} {lo hi : ℤ → ℤ} {B : ℤ}

theorem chain_mem_iff' (SG : SlotGeom q w τ σ p lo hi) (hp : p = p' + 1) (hB : 1 ≤ B) (K i : ℤ) :
    (∃ j : ℤ, 0 ≤ j ∧ j ≤ B - 1 ∧ 0 ≤ K - j * q ∧ K - j * q ≤ q + w - 1 ∧
        lo (K - j * q) + j * p' ≤ i ∧ i ≤ hi (K - j * q) + j * p') ↔
      0 ≤ K ∧ K ≤ B * q + w - 1 ∧ chainLo' q B p' lo K ≤ i ∧ i ≤ chainHi' q B σ p' hi K := by
  have hw := SG.w_pos
  have hwq := SG.w_lt
  have hq : 0 < q := by omega
  have hτ := SG.τ_lt
  have hσ := SG.σ_le
  have hσ1 := SG.σ_pos
  constructor
  · rintro ⟨j, hj0, hjB, h1, h2, h3, h4⟩
    have hK : 0 ≤ K := by nlinarith
    obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB hK
    have hlt : K < (j + 2) * q := by nlinarith
    have hcs := chainIdx_cases hq hj0 hjB (by linarith) hlt
    unfold chainLo' chainHi'
    generalize chainIdx q B K = J at *
    have hJq : J * q ≤ (B - 1) * q := by nlinarith
    rcases hcs with hj | hj
    · subst hj
      refine ⟨hK, by nlinarith, by omega, ?_⟩
      split_ifs <;> omega
    · subst hj
      have e : K - (J - 1) * q = q + (K - J * q) := by ring
      have hj' : (J - 1) * p' = J * p' - p' := by ring
      rw [e] at h2 h3 h4
      rw [hj'] at h3 h4
      have haw : K - J * q < w := by omega
      refine ⟨hK, by nlinarith, ?_, ?_⟩
      · by_cases hat : K - J * q < τ
        · have := SG.elo_lt (K - J * q) ha0 hat
          omega
        · have := SG.elo_ge (K - J * q) (by omega) haw
          omega
      · by_cases hsa : σ ≤ K - J * q
        · have := SG.ehi_ge (K - J * q) hsa haw
          rw [if_neg (fun h => by omega)]; omega
        · have := SG.ehi_lt (K - J * q) ha0 (by omega)
          rw [if_pos ⟨by omega, by omega⟩]; omega
  · rintro ⟨hK, hKB, hl, hh⟩
    obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB hK
    unfold chainLo' chainHi' at *
    generalize chainIdx q B K = J at *
    have haq' : K - J * q ≤ q + w - 1 := by
      by_cases h : J < B - 1
      · have := haq h; omega
      · have hJe : J = B - 1 := by omega
        have : B * q = J * q + q := by rw [hJe]; ring
        omega
    by_cases hA : 1 ≤ J ∧ K - J * q < w
    · by_cases hi1 : i ≤ hi (K - J * q) + J * p'
      · exact ⟨J, hJ0, hJB, ha0, haq', hl, hi1⟩
      · have e : K - (J - 1) * q = q + (K - J * q) := by ring
        have hj' : (J - 1) * p' = J * p' - p' := by ring
        have hle := SG.shape.ne (K - J * q) ha0 haq'
        refine ⟨J - 1, by omega, by omega, by omega, by omega, ?_⟩
        rw [e, hj']
        have hc : 1 ≤ J ∧ K - J * q < σ := by
          by_contra hn
          rw [if_neg hn] at hh; omega
        rw [if_pos hc] at hh
        by_cases hat : K - J * q < τ
        · have h1 := SG.elo_lt (K - J * q) ha0 hat
          have h2 := SG.ehi_lt (K - J * q) ha0 hc.2
          omega
        · have h1 := SG.elo_ge (K - J * q) (by omega) hA.2
          have h2 := SG.ehi_lt (K - J * q) ha0 hc.2
          omega
    · refine ⟨J, hJ0, hJB, ha0, haq', hl, ?_⟩
      have : ¬ (1 ≤ J ∧ K - J * q < σ) := fun h => hA ⟨h.1, by omega⟩
      rw [if_neg this] at hh
      omega

theorem chain_step' (SG : SlotGeom q w τ σ p lo hi) (hp : p = p' + 1) (hB : 1 ≤ B)
    (hcapW : σ = w → hi (w - 1) = hi w) {k : ℤ} (hk0 : 0 < k) (hkB : k ≤ B * q + w - 1) :
    (chainLo' q B p' lo (k - 1) - chainLo' q B p' lo k = 0 ∨
      chainLo' q B p' lo (k - 1) - chainLo' q B p' lo k = 1) ∧
    (chainHi' q B σ p' hi (k - 1) - chainHi' q B σ p' hi k = 0 ∨
      chainHi' q B σ p' hi (k - 1) - chainHi' q B σ p' hi k = 1) := by
  have hw := SG.w_pos
  have hwq := SG.w_lt
  have hq : 0 < q := by omega
  have hτ := SG.τ_lt
  have hστ := SG.σ_pos
  have hσw := SG.σ_le
  have hsh := SG.shape
  have hrk := chain_range hq hB (by omega) (by omega : 0 ≤ k) hkB
  have hrk' := chain_range hq hB (by omega) (by omega : 0 ≤ k - 1) (by omega : k - 1 ≤ B * q + w - 1)
  obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB (by omega : 0 ≤ k)
  obtain ⟨hJ0', hJB', ha0', haq'⟩ := chainIdx_spec hq hB (by omega : 0 ≤ k - 1)
  have hcs := chainIdx_pred hq hB (by omega : 1 ≤ k)
  unfold chainLo' chainHi'
  generalize chainIdx q B (k - 1) = J' at *
  generalize chainIdx q B k = J at *
  rcases hcs with rfl | ⟨rfl, hkJ, hJ1⟩
  · have e : k - 1 - J' * q = (k - J' * q) - 1 := by ring
    rw [e]
    have ha1 : 1 ≤ k - J' * q := by omega
    have hb1 := hsh.stepLo (k - J' * q) (by omega) hrk
    have hb2 := hsh.stepHi (k - J' * q) (by omega) hrk
    refine ⟨by omega, ?_⟩
    by_cases hc1 : 1 ≤ J' ∧ k - J' * q - 1 < σ
    · by_cases hc2 : k - J' * q < σ
      · rw [if_pos hc1, if_pos ⟨hc1.1, hc2⟩]; omega
      · have hat : k - J' * q = σ := by omega
        rw [if_pos hc1, if_neg (fun h => hc2 h.2)]
        rw [hat] at hb2 ⊢
        by_cases hs : σ < w
        · have := SG.capB hs; omega
        · have hsw : σ = w := le_antisymm hσw (not_lt.mp hs)
          have := hcapW hsw; rw [← hsw] at this; omega
    · rw [if_neg hc1]
      by_cases hc2 : 1 ≤ J' ∧ k - J' * q < σ
      · exfalso; apply hc1; exact ⟨hc2.1, by omega⟩
      · rw [if_neg hc2]; omega
  · have e : k - 1 - (J - 1) * q = q - 1 := by rw [hkJ]; ring
    have e2 : k - J * q = 0 := by omega
    rw [e, e2]
    have b1 := hsh.stepLo q (by omega) (by omega)
    have b2 := hsh.stepHi q (by omega) (by omega)
    have hj' : (J - 1) * p' = J * p' - p' := by ring
    rw [hj']
    have h4 := SG.ehi_lt 0 le_rfl (by omega)
    rw [add_zero] at h4
    have hnc : ¬ (1 ≤ J - 1 ∧ q - 1 < σ) := fun h => by omega
    rw [if_neg hnc, if_pos ⟨hJ1, hστ⟩]
    refine ⟨?_, by omega⟩
    by_cases hτ0 : 0 < τ
    · have h3 := SG.elo_lt 0 le_rfl hτ0
      rw [add_zero] at h3
      omega
    · have h3 := SG.elo_ge 0 (by omega) (by omega)
      rw [add_zero] at h3
      have h5 := SG.upperH
      have h6 := hsh.endLo
      have hτ00 : τ = 0 := le_antisymm (not_lt.mp hτ0) SG.τ_nonneg
      subst hτ00
      rw [add_zero] at h5
      omega

theorem chainLo'_small (hq : 0 < q) (hB : 1 ≤ B) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < q) :
    chainLo' q B p' lo r = lo r := by
  unfold chainLo'; rw [chainIdx_small hq hB h0 h1]; simp

theorem chainHi'_small (hq : 0 < q) (hB : 1 ≤ B) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < q) :
    chainHi' q B σ p' hi r = hi r := by
  unfold chainHi'; rw [chainIdx_small hq hB h0 h1]; simp

theorem chainLo'_top (hq : 0 < q) {K : ℤ} (h : (B - 1) * q ≤ K) :
    chainLo' q B p' lo K = lo (K - (B - 1) * q) + (B - 1) * p' := by
  unfold chainLo'; rw [chainIdx_top hq h]

theorem chainHi'_top (hq : 0 < q) {K : ℤ} (h : (B - 1) * q ≤ K) (hσ : σ ≤ K - (B - 1) * q) :
    chainHi' q B σ p' hi K = hi (K - (B - 1) * q) + (B - 1) * p' := by
  unfold chainHi'; rw [chainIdx_top hq h]
  rw [if_neg (fun h' => by omega)]; ring

theorem chain_slotGeom' (SG : SlotGeom q w τ σ p lo hi) (hp : p = p' + 1) (hB : 1 ≤ B)
    (hcapW : σ = w → hi (w - 1) = hi w) :
    SlotGeom (B * q) w τ σ (B * p' + 1) (chainLo' q B p' lo) (chainHi' q B σ p' hi) := by
  have hw := SG.w_pos
  have hwq := SG.w_lt
  have hq : 0 < q := by omega
  have hτ := SG.τ_lt
  have hτ0 := SG.τ_nonneg
  have hσ := SG.σ_pos
  have hσw := SG.σ_le
  have hsh := SG.shape
  have hBq : q ≤ B * q := by nlinarith
  have e1 : ∀ r, B * q + r - (B - 1) * q = q + r := fun r => by ring
  have hqq : (B - 1) * q ≤ B * q - 1 := by nlinarith
  have hBp : (B - 1) * p' + p' = B * p' := by ring
  refine
    { w_pos := hw
      w_lt := by omega
      σ_pos := hσ
      σ_le := hσw
      τ_nonneg := hτ0
      τ_lt := hτ
      shape := ⟨by omega, ?_, fun k hk0 hk1 => (chain_step' SG hp hB hcapW (by omega) hk1).1,
        fun k hk0 hk1 => (chain_step' SG hp hB hcapW (by omega) hk1).2, ?_, ?_⟩
      elo_lt := ?_
      elo_ge := ?_
      ehi_lt := ?_
      ehi_ge := ?_
      sing_w := ?_
      sing_q := ?_
      pos := ?_
      capB := ?_
      lowerH := ?_
      upperH := ?_ }
  · intro k hk0 hk1
    have hr := chain_range hq hB (by omega) hk0 hk1
    obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB hk0
    have := hsh.ne (k - chainIdx q B k * q) ha0 hr
    unfold chainLo' chainHi'
    split_ifs <;> omega
  · rw [chainLo'_small hq hB le_rfl hq, chainHi'_small hq hB le_rfl hq]; exact hsh.endLo
  · have hK : (B - 1) * q ≤ B * q + w - 1 := by omega
    have ha : B * q + w - 1 - (B - 1) * q = q + w - 1 := by ring
    rw [chainLo'_top hq hK, chainHi'_top hq hK (by omega), ha]
    rw [hsh.endHi]
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainLo'_top hq hK, e1, chainLo'_small hq hB h0 (by omega)]
    have := SG.elo_lt r h0 h1
    nlinarith
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainLo'_top hq hK, e1, chainLo'_small hq hB (by omega) (by omega)]
    have := SG.elo_ge r h0 h1
    nlinarith
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainHi'_top hq hK (by rw [e1]; omega), e1, chainHi'_small hq hB h0 (by omega)]
    have := SG.ehi_lt r h0 h1
    nlinarith
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainHi'_top hq hK (by rw [e1]; omega), e1, chainHi'_small hq hB (by omega) (by omega)]
    have := SG.ehi_ge r h0 h1
    nlinarith
  · rw [chainLo'_small hq hB (by omega) (by omega), chainHi'_small hq hB (by omega) (by omega)]
    exact SG.sing_w
  · have hK : (B - 1) * q ≤ B * q - 1 := hqq
    have ha : B * q - 1 - (B - 1) * q = q - 1 := by ring
    rw [chainLo'_top hq hK, chainHi'_top hq hK (by omega), ha]
    have := SG.sing_q
    omega
  · intro r h0 h1
    rw [chainLo'_small hq hB h0 (by omega), chainHi'_small hq hB h0 (by omega)]
    exact SG.pos r h0 h1
  · intro hs
    rw [chainHi'_small hq hB (by omega) (by omega), chainHi'_small hq hB (by omega) (by omega)]
    exact SG.capB hs
  · rw [chainLo'_small hq hB (by omega) (by omega), chainHi'_small hq hB (by omega) (by omega)]
    exact SG.lowerH
  · have hK1 : (B - 1) * q ≤ B * q + τ - 1 := by omega
    have hK2 : (B - 1) * q ≤ B * q + τ := by omega
    have a1 : B * q + τ - 1 - (B - 1) * q = q + τ - 1 := by ring
    have a2 : B * q + τ - (B - 1) * q = q + τ := by ring
    rw [chainLo'_top hq hK1, chainHi'_top hq hK2 (by omega), a1, a2]
    have := SG.upperH
    omega

end SkewRibbonPeriod
