-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Literal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Literal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Literal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Residue
import SkewRibbonPeriod.Coincident.Clock.ScaledEx
import SkewRibbonPeriod.Coincident.Entry.LiteralEdges
import SkewRibbonPeriod.Reduction.SeamSource

/-!
# The marked slots of the bands are literal

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`; `eq:literal-mark-slots`): "Every edge is literal:
`B_i = B_{i+B}`.  Original `A`-periodicity and the complete range `0 ≤ i ≤ r` cover all `A` residue
representatives.  Coprimality synchronizes the full word."

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Matrix SkewGluing PoleOrder

variable {κ u g L τ : ℕ} {hr : ℤ → ℝ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ} {φ : Lambda}

/-! ### Standing data of two bands with one core -/

section Standing

variable {J K J' K' : Fin (κ + 1) → ℕ}

theorem Bits01_of_band (ha : BandOK u J K) :
    Bits01 (ind (allCols K)) (ind (allRows J)) (u : ℤ) := fun _ _ => ⟨ind_bits _ _, ind_bits _ _⟩

/-- **The standing data of two bands whose indicator differences agree.** -/
theorem band_standing (ha : BandOK u J K) (ha' : BandOK u J' K') (hu : 1 ≤ u)
    (hd : ∀ k ∈ Ico 1 (u : ℤ), ind (allCols K) k - ind (allRows J) k =
      ind (allCols K') k - ind (allRows J') k) :
    StandingF (allRows J \ allCols K) (allCols K \ allRows J) (slot J K) (slot J' K') u u 0 ∧
      (∀ z ∈ slot J K \ slot J' K' ∪ slot J' K' \ slot J K, 0 < z ∧ z < u) ∧
      allRows J \ allCols K = allRows J' \ allCols K' ∧
      allCols K \ allRows J = allCols K' \ allRows J' ∧
      (allRows J \ allCols K) ∪ slot J K = allRows J ∧
      (allCols K \ allRows J) ∪ slot J K = allCols K ∧
      (allRows J' \ allCols K') ∪ slot J' K' = allRows J' ∧
      (allCols K' \ allRows J') ∪ slot J' K' = allCols K' := by
  have hb := Bits01_of_band ha
  have hb' := Bits01_of_band ha'
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := window_standing (m := (u : ℤ)) (a := ind (allCols K))
    (b := ind (allRows J)) (a' := ind (allCols K')) (b' := ind (allRows J'))
    (by exact_mod_cast hu) hb hb' hd (band_sums ha).1 (band_sums ha).2
  simp only [← allRows_eq_win ha, ← allCols_eq_win ha, ← allRows_eq_win ha',
    ← allCols_eq_win ha'] at s1 s2 s3 s4 s5 s6
  have e1 : allRows J \ allCols K = allRows J' \ allCols K' := by
    have := core_rows_eq (m := (u : ℤ)) (by exact_mod_cast hu) hb hb' hd
    simpa only [← allRows_eq_win ha, ← allCols_eq_win ha, ← allRows_eq_win ha',
      ← allCols_eq_win ha'] using this
  have e2 : allCols K \ allRows J = allCols K' \ allRows J' := by
    have := core_cols_eq (m := (u : ℤ)) (by exact_mod_cast hu) hb hb' hd
    simpa only [← allRows_eq_win ha, ← allCols_eq_win ha, ← allRows_eq_win ha',
      ← allCols_eq_win ha'] using this
  refine ⟨s1, s2, e1, e2, s3, s4, ?_, ?_⟩
  · rw [← e1]; exact s5
  · rw [← e2]; exact s6

end Standing


/-! ### Indicator differences from the heights -/

section Heights

variable {m : ℕ}

theorem win1_card (f : Fin m → ℕ) (hf : Function.Injective f) {t : ℕ} (ht : 1 ≤ t) :
    (univ.filter fun i => t - 1 < f i ∧ f i ≤ t).card = if ∃ i, f i = t then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    refine le_antisymm (card_win_le_one f hf t ht) (Nat.one_le_iff_ne_zero.mpr ?_)
    rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
    exact ⟨i, by simp only [mem_filter, mem_univ, true_and]; omega⟩
  · rw [Finset.card_eq_zero]
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    exact h ⟨i, by omega⟩

theorem hgt_step (ρ κ' : Fin m → ℕ) (hρ : Function.Injective ρ) (hκ : Function.Injective κ')
    {t : ℕ} (ht : 1 ≤ t) :
    hgtN ρ κ' t - hgtN ρ κ' (t - 1) =
      (if ∃ j, κ' j = t then 1 else 0) - (if ∃ i, ρ i = t then 1 else 0) := by
  have h := win_card ρ κ' (lo := t - 1) (hi := t) (by omega)
  rw [win1_card ρ hρ ht, win1_card κ' hκ ht] at h
  push_cast at h
  split_ifs at h ⊢ <;> omega

end Heights

section BandInd

variable {n : ℕ}

theorem ind_diff_hgt (ρ κ' : Fin n → ℕ) (hρ : Function.Injective ρ) (hκ : Function.Injective κ')
    {c k : ℕ} (hk : 1 ≤ k) (hck : 1 ≤ c * g + k)
    (hmemJ : (∃ i, ρ i = c * g + k) ↔ ∃ t, Jv c t = k)
    (hmemK : (∃ j, κ' j = c * g + k) ↔ ∃ t, Kv c t = k) :
    ind (allCols (Kv c)) (k : ℤ) - ind (allRows (Jv c)) (k : ℤ) =
      hgtN ρ κ' (c * g + k) - hgtN ρ κ' (c * g + k - 1) := by
  rw [hgt_step ρ κ' hρ hκ hck]
  have hJ : ((k : ℤ) ∈ allRows (Jv c)) ↔ ∃ i, ρ i = c * g + k := by
    rw [hmemJ, mem_allRows]
    constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by exact_mod_cast ht⟩
  have hK : ((k : ℤ) ∈ allCols (Kv c)) ↔ ∃ j, κ' j = c * g + k := by
    rw [hmemK, mem_allCols]
    constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by exact_mod_cast ht⟩
  unfold ind
  simp only [hJ, hK]

/-- **The indicator differences of the internal bands agree**, from the periodic heights. -/
theorem ind_diff_internal (ρ κ' : Fin n → ℕ) (hρ : Function.Injective ρ)
    (hκ : Function.Injective κ') (hug : u < g)
    (hper : ∀ t, u < t → t + g < L * g → hgtN ρ κ' (t + g) = hgtN ρ κ' t)
    (hmemJ : ∀ c, 1 ≤ c → c < L → ∀ d, d ≤ u → ((∃ i, ρ i = c * g + d) ↔ ∃ t, Jv c t = d))
    (hmemK : ∀ c, 1 ≤ c → c < L → ∀ d, d ≤ u → ((∃ j, κ' j = c * g + d) ↔ ∃ t, Kv c t = d)) :
    ∀ c c', 1 ≤ c → c ≤ c' → c' < L → ∀ k : ℕ, 1 ≤ k → k ≤ u →
      ind (allCols (Kv c)) (k : ℤ) - ind (allRows (Jv c)) (k : ℤ) =
        ind (allCols (Kv c')) (k : ℤ) - ind (allRows (Jv c')) (k : ℤ) := by
  have step : ∀ c, 1 ≤ c → c + 1 < L → ∀ k : ℕ, 1 ≤ k → k ≤ u →
      ind (allCols (Kv c)) (k : ℤ) - ind (allRows (Jv c)) (k : ℤ) =
        ind (allCols (Kv (c + 1))) (k : ℤ) - ind (allRows (Jv (c + 1))) (k : ℤ) := by
    intro c hc hcL k hk hku
    have hg : 0 < g := by omega
    have e1 := ind_diff_hgt (Jv := Jv) (Kv := Kv) (g := g) ρ κ' hρ hκ (c := c) hk
      (by have := Nat.mul_pos (show 0 < c by omega) hg; omega)
      (hmemJ c hc (by omega) k hku) (hmemK c hc (by omega) k hku)
    have e2 := ind_diff_hgt (Jv := Jv) (Kv := Kv) (g := g) ρ κ' hρ hκ (c := c + 1) hk
      (by have := Nat.mul_pos (show 0 < c + 1 by omega) hg; omega)
      (hmemJ (c + 1) (by omega) hcL k hku) (hmemK (c + 1) (by omega) hcL k hku)
    rw [e1, e2]
    have hcg : g ≤ c * g := Nat.le_mul_of_pos_left g hc
    have hLg : (c + 1 + 1) * g ≤ L * g := Nat.mul_le_mul_right g hcL
    have h1 : (c + 1) * g + k = c * g + k + g := by ring
    have h2 : c * g + k + g - 1 = (c * g + k - 1) + g := by omega
    rw [h1, h2, hper (c * g + k) (by omega) (by rw [Nat.add_mul, one_mul] at hLg; omega),
      hper (c * g + k - 1) (by omega) (by rw [Nat.add_mul, one_mul] at hLg; omega)]
  intro c c' hc hcc' hc'
  induction c', hcc' using Nat.le_induction with
  | base => intros; rfl
  | succ c' hle ih =>
    intro k hk hku
    rw [ih (by omega) k hk hku]
    exact step c' (by omega) hc' k hk hku

end BandInd

/-! ### Contact data of the residue coframes -/

section Contact

variable (S : BandSetup hr g u L τ κ Jv Kv φ)
include S

theorem portQ_ne (a : ℕ) :
    Contacts.portQ (hgen hr u) (JvZ Jv a) (KvZ Kv a) 0 (Fin.last κ) ≠ 0 := by
  have hε := eps_trans S
  intro h0
  have := port_res_eps S a
  unfold Contacts.portQ at h0
  rw [h0, mul_zero, resAt_zero hε] at this
  exact portC_ne S this.symm

/-- **The residue coframes of two bands are contact data on the generator `ν⁻¹ · hSeries hr`.** -/
theorem band_contactData {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    ContactData (hsc hr) (bandRows Jv a) (bandRows Jv b) (bandCols Kv a) (bandCols Kv b) u 0
      (bandR hr u Jv Kv a) (bandL hr u Jv Kv a) (bandR hr u Jv Kv b) (bandL hr u Jv Kv b) := by
  have hε := eps_trans S
  have hMu : ∀ a ≤ L, IsUnit (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a)).det :=
    fun a ha => blockMat_det_ne hε (hdet_phys S a ha)
  have c0 := block_contactData (h := hgen hr u) (hJ_inj S a) (hK_inj S a) (hJ_inj S b)
    (hK_inj S b) (hMu a ha) (hMu b hb) (portQ_ne S a) (portQ_ne S b) (j0E := 0)
    (k0E := Fin.last κ) (j0F := 0) (k0F := Fin.last κ) (u := (u : ℤ)) (hJ_zero S a)
    (hJ_zero S b) (hK_last S a) (hK_last S b)
  have hρ : ∀ a ≤ L, resAt (F := HF) (eps hr u Jv Kv)
      (eps hr u Jv Kv * (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a))⁻¹ (Fin.last κ) 0) ≠ 0 :=
    fun a _ => by rw [port_res_eps S a]; exact portC_ne S
  have hreg := fun a (ha : a ≤ L) => cof_reg hε (j0 := (0 : Fin (κ + 1))) (k0 := Fin.last κ)
    (hdet_phys S a ha) (fun i j => isRegAt_blockMat S a i j) (hρ a ha)
  have c1 := ContactData.residue hε (fun d => isRegAt_hgen S d) c0
    (fun j => (hreg a ha j).2) (fun i => (hreg a ha i).1) (fun j => (hreg b hb j).2)
    (fun i => (hreg b hb i).1)
  have c2 := c1.update (u := (u : ℤ)) (h' := hsc hr)
    (fun d hd => hh'_phys S d hd)
    (fun i hi => by obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact hJ_le S a j)
    (fun i hi => by obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact hJ_le S b j)
    (fun i hi => by obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact hK_nn a j)
    (fun i hi => by obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact hK_nn b j)
  exact c2

end Contact

end SkewRibbonPeriod
