-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupDiag.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupDiag.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupDiag.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupSlotGeom

/-!
# Diagonal rows of a chain of `B` copies

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`): the diagonals of `G = V_B ∘_ω E` for a row `V_B`.

Given slot geometry `lo`, `hi` of `E` with period `q`, width `w`, row shift `p` and phases
`(σ, τ)`, the union of the `B` copies `E + j v` has, on the content `K = J q + a` with
`J = min (B - 1) (K / q)`, the rows `[lo a + J p - [1 ≤ J ∧ a < τ], hi a + J p]`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold

/-- The copy index of the content `K` in a chain of `B` copies of period `q`. -/
def chainIdx (q B K : ℤ) : ℤ := min (B - 1) (K / q)

/-- First row of the chain at content `K`. -/
def chainLo (q B τ p : ℤ) (lo : ℤ → ℤ) (K : ℤ) : ℤ :=
  lo (K - chainIdx q B K * q) + chainIdx q B K * p -
    (if 1 ≤ chainIdx q B K ∧ K - chainIdx q B K * q < τ then 1 else 0)

/-- Last row of the chain at content `K`. -/
def chainHi (q B p : ℤ) (hi : ℤ → ℤ) (K : ℤ) : ℤ :=
  hi (K - chainIdx q B K * q) + chainIdx q B K * p

variable {q w τ σ p : ℤ} {lo hi : ℤ → ℤ} {B : ℤ}

theorem chainIdx_spec (hq : 0 < q) (hB : 1 ≤ B) {K : ℤ} (hK : 0 ≤ K) :
    0 ≤ chainIdx q B K ∧ chainIdx q B K ≤ B - 1 ∧ 0 ≤ K - chainIdx q B K * q ∧
      (chainIdx q B K < B - 1 → K - chainIdx q B K * q < q) := by
  have h1 : 0 ≤ K / q := Int.ediv_nonneg hK hq.le
  have h2 : K / q * q ≤ K := Int.ediv_mul_le K hq.ne'
  have h3 : K < (K / q + 1) * q := by
    have := Int.lt_ediv_add_one_mul_self K hq
    exact this
  unfold chainIdx
  rcases le_total (B - 1) (K / q) with h | h
  · rw [min_eq_left h]
    refine ⟨by omega, le_rfl, ?_, by omega⟩
    nlinarith
  · rw [min_eq_right h]
    refine ⟨h1, h, by linarith, fun _ => ?_⟩
    nlinarith

theorem chainIdx_cases (hq : 0 < q) {K j : ℤ} (hj0 : 0 ≤ j) (hjB : j ≤ B - 1)
    (h1 : j * q ≤ K) (h2 : K < (j + 2) * q) :
    j = chainIdx q B K ∨ j = chainIdx q B K - 1 := by
  have hK : 0 ≤ K := by nlinarith
  have a1 : j ≤ K / q := Int.le_ediv_of_mul_le hq h1
  have a2 : K / q < j + 2 := Int.ediv_lt_of_lt_mul hq (by linarith)
  unfold chainIdx
  rcases le_total (B - 1) (K / q) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem chain_mem_iff (SG : SlotGeom q w τ σ p lo hi) (hB : 1 ≤ B) (K i : ℤ) :
    (∃ j : ℤ, 0 ≤ j ∧ j ≤ B - 1 ∧ 0 ≤ K - j * q ∧ K - j * q ≤ q + w - 1 ∧
        lo (K - j * q) + j * p ≤ i ∧ i ≤ hi (K - j * q) + j * p) ↔
      0 ≤ K ∧ K ≤ B * q + w - 1 ∧ chainLo q B τ p lo K ≤ i ∧ i ≤ chainHi q B p hi K := by
  have hw := SG.w_pos
  have hwq := SG.w_lt
  have hq : 0 < q := by omega
  have hτ := SG.τ_lt
  have hσ := SG.σ_le
  constructor
  · rintro ⟨j, hj0, hjB, h1, h2, h3, h4⟩
    have hK : 0 ≤ K := by nlinarith
    obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB hK
    have hjq : j * q ≤ (B - 1) * q := by nlinarith
    have hlt : K < (j + 2) * q := by nlinarith
    have hcs := chainIdx_cases hq hj0 hjB (by linarith) hlt
    unfold chainLo chainHi
    generalize chainIdx q B K = J at *
    have hJq : J * q ≤ (B - 1) * q := by nlinarith
    rcases hcs with hj | hj
    · subst hj
      refine ⟨hK, by nlinarith, ?_, ?_⟩
      · split_ifs <;> omega
      · omega
    · subst hj
      have e : K - (J - 1) * q = q + (K - J * q) := by ring
      have hj' : (J - 1) * p = J * p - p := by ring
      rw [e] at h2 h3 h4
      rw [hj'] at h3 h4
      have haw : K - J * q < w := by omega
      refine ⟨hK, by nlinarith, ?_, ?_⟩
      · by_cases hat : K - J * q < τ
        · have := SG.elo_lt (K - J * q) ha0 hat
          rw [if_pos ⟨by omega, hat⟩]; omega
        · have := SG.elo_ge (K - J * q) (by omega) haw
          rw [if_neg (fun h => hat h.2)]; omega
      · by_cases hsa : σ ≤ K - J * q
        · have := SG.ehi_ge (K - J * q) hsa haw
          omega
        · have := SG.ehi_lt (K - J * q) ha0 (by omega)
          omega
  · rintro ⟨hK, hKB, hl, hh⟩
    obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB hK
    unfold chainLo chainHi at *
    generalize chainIdx q B K = J at *
    have haq' : K - J * q ≤ q + w - 1 := by
      by_cases h : J < B - 1
      · have := haq h; omega
      · have hJe : J = B - 1 := by omega
        have : B * q = J * q + q := by rw [hJe]; ring
        omega
    by_cases hA : 1 ≤ J ∧ K - J * q < w
    · by_cases hi1 : lo (K - J * q) + J * p ≤ i
      · exact ⟨J, hJ0, hJB, ha0, haq', hi1, by omega⟩
      · have e : K - (J - 1) * q = q + (K - J * q) := by ring
        have hj' : (J - 1) * p = J * p - p := by ring
        have hp := SG.pos (K - J * q) ha0 hA.2
        refine ⟨J - 1, by omega, by omega, by omega, by omega, ?_⟩
        rw [e, hj']
        by_cases hat : K - J * q < τ
        · have h1 := SG.elo_lt (K - J * q) ha0 hat
          rw [if_pos ⟨hA.1, hat⟩] at hl
          by_cases hsa : σ ≤ K - J * q
          · have h2 := SG.ehi_ge (K - J * q) hsa hA.2
            rw [if_pos hsa] at hp
            omega
          · have h2 := SG.ehi_lt (K - J * q) ha0 (by omega)
            rw [if_neg hsa] at hp
            omega
        · have h1 := SG.elo_ge (K - J * q) (by omega) hA.2
          rw [if_neg (fun h => hat h.2)] at hl
          by_cases hsa : σ ≤ K - J * q
          · have h2 := SG.ehi_ge (K - J * q) hsa hA.2
            rw [if_pos hsa] at hp
            omega
          · have h2 := SG.ehi_lt (K - J * q) ha0 (by omega)
            rw [if_neg hsa] at hp
            omega
    · refine ⟨J, hJ0, hJB, ha0, haq', ?_, by omega⟩
      have : ¬ (1 ≤ J ∧ K - J * q < τ) := fun h => hA ⟨h.1, by omega⟩
      rw [if_neg this] at hl
      omega

theorem ediv_pred (hq : 0 < q) {k : ℤ} (hk : 1 ≤ k) :
    (k - 1) / q = k / q ∨ ((k - 1) / q = k / q - 1 ∧ k = k / q * q) := by
  have a1 : (k - 1) / q ≤ k / q := Int.ediv_le_ediv hq (by omega)
  have a2 : k / q * q ≤ k := Int.ediv_mul_le k hq.ne'
  have a3 : k - 1 < ((k - 1) / q + 1) * q := Int.lt_ediv_add_one_mul_self _ hq
  have a4 : (k - 1) / q * q ≤ k - 1 := Int.ediv_mul_le _ hq.ne'
  rcases eq_or_lt_of_le a1 with h | h
  · exact Or.inl h
  · right
    have hd : (k - 1) / q + 1 ≤ k / q := h
    have hle : ((k - 1) / q + 1) * q ≤ k / q * q := by nlinarith
    have hE : k / q = (k - 1) / q + 1 := by
      by_contra hne
      have : (k - 1) / q + 2 ≤ k / q := by omega
      nlinarith
    refine ⟨by omega, ?_⟩
    rw [hE] at a2 ⊢
    nlinarith

theorem chainIdx_pred (hq : 0 < q) (hB : 1 ≤ B) {k : ℤ} (hk : 1 ≤ k) :
    chainIdx q B (k - 1) = chainIdx q B k ∨
      (chainIdx q B (k - 1) = chainIdx q B k - 1 ∧ k = chainIdx q B k * q ∧
        1 ≤ chainIdx q B k) := by
  unfold chainIdx
  have h0 : 0 ≤ k / q := Int.ediv_nonneg (by omega) hq.le
  rcases ediv_pred hq hk with h | ⟨h1, h2⟩
  · rw [h]; exact Or.inl rfl
  · rcases le_total (B - 1) (k / q) with hb | hb
    · rcases eq_or_lt_of_le hb with hb' | hb'
      · -- k / q = B - 1
        right
        rw [min_eq_right (by omega), min_eq_left (by omega)]
        refine ⟨by omega, ?_, ?_⟩
        · rw [← hb'] at h2; exact h2
        · rcases eq_or_lt_of_le h0 with h' | h'
          · exfalso; rw [← h'] at h2; omega
          · omega
      · left
        rw [min_eq_left (by omega), min_eq_left (by omega)]
    · right
      rw [min_eq_right (by omega), min_eq_right (by omega)]
      refine ⟨h1, h2, ?_⟩
      rcases eq_or_lt_of_le h0 with h' | h'
      · exfalso; rw [← h'] at h2; omega
      · omega

theorem chainIdx_small (hq : 0 < q) (hB : 1 ≤ B) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < q) :
    chainIdx q B r = 0 := by
  unfold chainIdx
  have : r / q = 0 := Int.ediv_eq_zero_of_lt h0 h1
  rw [this]; omega

theorem chainIdx_top (hq : 0 < q) {K : ℤ} (h : (B - 1) * q ≤ K) : chainIdx q B K = B - 1 := by
  unfold chainIdx
  have : B - 1 ≤ K / q := Int.le_ediv_of_mul_le hq h
  exact min_eq_left this

theorem chainLo_small (hq : 0 < q) (hB : 1 ≤ B) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < q) :
    chainLo q B τ p lo r = lo r := by
  unfold chainLo; rw [chainIdx_small hq hB h0 h1]; simp

theorem chainHi_small (hq : 0 < q) (hB : 1 ≤ B) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < q) :
    chainHi q B p hi r = hi r := by
  unfold chainHi; rw [chainIdx_small hq hB h0 h1]; simp

theorem chain_range (hq : 0 < q) (hB : 1 ≤ B) (hw : 0 ≤ w) {K : ℤ} (hK : 0 ≤ K)
    (hKB : K ≤ B * q + w - 1) :
    K - chainIdx q B K * q ≤ q + w - 1 := by
  obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB hK
  generalize chainIdx q B K = J at *
  by_cases h : J < B - 1
  · have := haq h; omega
  · have hJe : J = B - 1 := by omega
    have : B * q = J * q + q := by rw [hJe]; ring
    omega

theorem chain_step (SG : SlotGeom q w τ σ p lo hi) (hB : 1 ≤ B) {k : ℤ} (hk0 : 0 < k)
    (hkB : k ≤ B * q + w - 1) :
    (chainLo q B τ p lo (k - 1) - chainLo q B τ p lo k = 0 ∨
      chainLo q B τ p lo (k - 1) - chainLo q B τ p lo k = 1) ∧
    (chainHi q B p hi (k - 1) - chainHi q B p hi k = 0 ∨
      chainHi q B p hi (k - 1) - chainHi q B p hi k = 1) := by
  have hw := SG.w_pos
  have hwq := SG.w_lt
  have hq : 0 < q := by omega
  have hτ := SG.τ_lt
  have hστ := SG.σ_pos
  have hsh := SG.shape
  have hrk := chain_range hq hB (by omega) (by omega : 0 ≤ k) hkB
  have hrk' := chain_range hq hB (by omega) (by omega : 0 ≤ k - 1) (by omega : k - 1 ≤ B * q + w - 1)
  obtain ⟨hJ0, hJB, ha0, haq⟩ := chainIdx_spec hq hB (by omega : 0 ≤ k)
  obtain ⟨hJ0', hJB', ha0', haq'⟩ := chainIdx_spec hq hB (by omega : 0 ≤ k - 1)
  have hcs := chainIdx_pred hq hB (by omega : 1 ≤ k)
  unfold chainLo chainHi
  generalize chainIdx q B (k - 1) = J' at *
  generalize chainIdx q B k = J at *
  rcases hcs with rfl | ⟨rfl, hkJ, hJ1⟩
  · -- same copy
    have e : k - 1 - J' * q = (k - J' * q) - 1 := by ring
    rw [e]
    have ha1 : 1 ≤ k - J' * q := by omega
    have hb1 := hsh.stepLo (k - J' * q) (by omega) hrk
    have hb2 := hsh.stepHi (k - J' * q) (by omega) hrk
    refine ⟨?_, by omega⟩
    by_cases hc1 : 1 ≤ J' ∧ k - J' * q - 1 < τ
    · by_cases hc2 : k - J' * q < τ
      · rw [if_pos hc1, if_pos ⟨hc1.1, hc2⟩]; omega
      · -- a = τ: the lower step is forced to be 1
        have hat : k - J' * q = τ := by omega
        have h1 := SG.elo_lt (τ - 1) (by omega) (by omega)
        have h2 := SG.elo_ge τ le_rfl hτ
        have h3 := hsh.stepLo (q + τ) (by omega) (by omega)
        have e2 : q + τ - 1 = q + (τ - 1) := by ring
        rw [e2] at h3
        rw [if_pos hc1, if_neg (fun h => hc2 h.2)]
        rw [hat] at hb1 ⊢
        omega
    · rw [if_neg hc1]
      by_cases hc2 : 1 ≤ J' ∧ k - J' * q < τ
      · exfalso; apply hc1; exact ⟨hc2.1, by omega⟩
      · rw [if_neg hc2]; omega
  · -- boundary between copies J - 1 and J
    have e : k - 1 - (J - 1) * q = q - 1 := by rw [hkJ]; ring
    have e2 : k - J * q = 0 := by omega
    rw [e, e2]
    have hqm : 1 ≤ q := by omega
    have b1 := hsh.stepLo q (by omega) (by omega)
    have b2 := hsh.stepHi q (by omega) (by omega)
    have hj' : (J - 1) * p = J * p - p := by ring
    rw [hj']
    have h4 := SG.ehi_lt 0 le_rfl (by omega)
    rw [add_zero] at h4
    have hnc : ¬ (1 ≤ J - 1 ∧ q - 1 < τ) := fun h => by omega
    rw [if_neg hnc]
    refine ⟨?_, by omega⟩
    by_cases hτ0 : 0 < τ
    · have h3 := SG.elo_lt 0 le_rfl hτ0
      rw [add_zero] at h3
      rw [if_pos ⟨hJ1, hτ0⟩]; omega
    · have h3 := SG.elo_ge 0 (by omega) (by omega)
      rw [add_zero] at h3
      rw [if_neg (fun h => hτ0 h.2)]; omega

theorem chainLo_top (hq : 0 < q) {K : ℤ} (h : (B - 1) * q ≤ K) (hτ : τ ≤ K - (B - 1) * q) :
    chainLo q B τ p lo K = lo (K - (B - 1) * q) + (B - 1) * p := by
  unfold chainLo; rw [chainIdx_top hq h]
  rw [if_neg (fun h' => by omega)]; ring

theorem chainHi_top (hq : 0 < q) {K : ℤ} (h : (B - 1) * q ≤ K) :
    chainHi q B p hi K = hi (K - (B - 1) * q) + (B - 1) * p := by
  unfold chainHi; rw [chainIdx_top hq h]

theorem chain_slotGeom (SG : SlotGeom q w τ σ p lo hi) (hB : 1 ≤ B) :
    SlotGeom (B * q) w τ σ (B * p) (chainLo q B τ p lo) (chainHi q B p hi) := by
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
  have e2 : (B - 1) * p + p = B * p := by ring
  have hqq : (B - 1) * q ≤ B * q - 1 := by nlinarith
  refine
    { w_pos := hw
      w_lt := by omega
      σ_pos := hσ
      σ_le := hσw
      τ_nonneg := hτ0
      τ_lt := hτ
      shape := ⟨by omega, ?_, fun k hk0 hk1 => (chain_step SG hB (by omega) hk1).1,
        fun k hk0 hk1 => (chain_step SG hB (by omega) hk1).2, ?_, ?_⟩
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
    unfold chainLo chainHi
    split_ifs <;> omega
  · rw [chainLo_small hq hB le_rfl hq, chainHi_small hq hB le_rfl hq]; exact hsh.endLo
  · have hK : (B - 1) * q ≤ B * q + w - 1 := by omega
    have ha : B * q + w - 1 - (B - 1) * q = q + w - 1 := by ring
    rw [chainLo_top hq hK (by omega), chainHi_top hq hK, ha]
    rw [hsh.endHi]
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainLo_top hq hK (by rw [e1]; omega), e1, chainLo_small hq hB h0 (by omega)]
    have := SG.elo_lt r h0 h1
    nlinarith
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainLo_top hq hK (by rw [e1]; omega), e1, chainLo_small hq hB (by omega) (by omega)]
    have := SG.elo_ge r h0 h1
    nlinarith
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainHi_top hq hK, e1, chainHi_small hq hB h0 (by omega)]
    have := SG.ehi_lt r h0 h1
    nlinarith
  · intro r h0 h1
    have hK : (B - 1) * q ≤ B * q + r := by omega
    rw [chainHi_top hq hK, e1, chainHi_small hq hB (by omega) (by omega)]
    have := SG.ehi_ge r h0 h1
    nlinarith
  · rw [chainLo_small hq hB (by omega) (by omega), chainHi_small hq hB (by omega) (by omega)]
    exact SG.sing_w
  · have hK : (B - 1) * q ≤ B * q - 1 := hqq
    have ha : B * q - 1 - (B - 1) * q = q - 1 := by ring
    rw [chainLo_top hq hK (by omega), chainHi_top hq hK, ha]
    have := SG.sing_q
    omega
  · intro r h0 h1
    rw [chainLo_small hq hB h0 (by omega), chainHi_small hq hB h0 (by omega)]
    exact SG.pos r h0 h1
  · intro hs
    rw [chainHi_small hq hB (by omega) (by omega), chainHi_small hq hB (by omega) (by omega)]
    exact SG.capB hs
  · rw [chainLo_small hq hB (by omega) (by omega), chainHi_small hq hB (by omega) (by omega)]
    exact SG.lowerH
  · have hK1 : (B - 1) * q ≤ B * q + τ - 1 := by omega
    have hK2 : (B - 1) * q ≤ B * q + τ := by omega
    have a1 : B * q + τ - 1 - (B - 1) * q = q + τ - 1 := by ring
    have a2 : B * q + τ - (B - 1) * q = q + τ := by ring
    rw [chainLo_top hq hK1 (by omega), chainHi_top hq hK2, a1, a2]
    have := SG.upperH
    omega

end SkewRibbonPeriod
