-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Fold/LineOuter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Fold/LineOuter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Fold/LineOuter.lean (dependency closure of the cell admission)
import SkewGluing.Decoder
import SkewGluing.OrdinaryDrift
import SkewGluing.FoldSupplied.Basics
import SkewRibbonPeriod.Fold.GenericBits

/-!
# The outer of a period-`g` chart with `g`-periodic boundary words is a line

Formalizes `shields-2026-skew-ribbon-period.tex`, "A fold from one original line chart"
(`sec:fold`, `thm:fold`): the assertion that the new outer bits
\((A_j^{D_L},B_j^{D_L})\) form a constant equal pair, so that \(D_L\) is an actual row or column.

`IsLineOuter D m` says `D` is, up to translation, the row (all bits `0`) or the column (all bits
`1`) of `m` cells.  `isLineOuter_of_const_bits` recognizes it from constant interior bits of a
connected skew diagram, and `isLineOuter_of_ports` reads the bits of the outer of any proper legal
chart of period `g` and width `c < g` off the ports of the parent
(`SkewGluing.MarkedInner.IsLegal.compose_ports`): the port positions of the `L - 1` interior blocks
all lie in the `g`-periodic interior `c < k < L g`, so every port bit is constant.

**Differs from the paper's route.**  The paper obtains constancy from the explicit coding formula
of the folded outer; here constancy is read from the generic port table of the chart, in every
attachment case at once.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- `D` is the row or the column of `m` cells, up to translation. -/
def IsLineOuter (D : Diagram) (m : ℕ) : Prop :=
  ∃ lam : ℤ, (lam = 0 ∨ lam = 1) ∧ ∃ t : ℤ × ℤ,
    D = SkewGluing.translate t (FoldSupplied.lineOuter m lam)

/-- A connected skew diagram of span `m ≥ 2` whose interior bits are constant is a line. -/
theorem isLineOuter_of_const_bits {D : Diagram} (hD : IsConnectedSkew D) {m : ℕ} (hm : 2 ≤ m)
    (hsp : span D = m) {α β : ℤ} (hA : ∀ k : ℕ, 1 ≤ k → k < m → wordA D k = α)
    (hB : ∀ k : ℕ, 1 ≤ k → k < m → wordB D k = β) : IsLineOuter D m := by
  have hbd := isBitData_of_isConnectedSkew hD
  rw [hsp] at hbd
  obtain ⟨-, hbits, -, hlast⟩ := hbd
  have hα : α = 0 ∨ α = 1 := by
    have := (hbits 1 le_rfl (by omega)).1
    simpa [← hA 1 le_rfl (by omega), wordA] using this
  have hαβ : α = β := by
    have e : heightWord (fun k : ℕ => bitA D (minContent D + k))
        (fun k : ℕ => bitB D (minContent D + k)) (m - 1) = 1 + ((m - 1 : ℕ) : ℤ) * (α - β) := by
      unfold heightWord
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => α - β)]
      · simp [mul_sub]
      · intro i hi
        rw [Finset.mem_range] at hi
        have h1 := hA (i + 1) (by omega) (by omega)
        have h2 := hB (i + 1) (by omega) (by omega)
        simp only [wordA, wordB] at h1 h2
        change bitA D (minContent D + ((i + 1 : ℕ) : ℤ)) - bitB D (minContent D + ((i + 1 : ℕ) : ℤ))
          = α - β
        rw [h1, h2]
    rw [e] at hlast
    have hm1 : (0 : ℤ) < ((m - 1 : ℕ) : ℤ) := by omega
    have : ((m - 1 : ℕ) : ℤ) * (α - β) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst hαβ
  have hbdL := FoldSupplied.isBitData_line (m := m) (by omega) hα
  have hcL := isConnectedSkew_fromBits hbdL
  obtain ⟨v, hv⟩ := eq_translate_of_bits hD hcL (by rw [hsp]; exact (span_fromBits hbdL).symm)
    (fun k h1 h2 => by
      rw [hsp] at h2
      have := hA k h1 h2
      simp only [wordA] at this
      rw [this]
      exact (bitA_fromBits hbdL h1 h2).symm)
    (fun k h1 h2 => by
      rw [hsp] at h2
      have := hB k h1 h2
      simp only [wordB] at this
      rw [this]
      exact (bitB_fromBits hbdL h1 h2).symm)
  refine ⟨α, hα, -v, ?_⟩
  have e : FoldSupplied.lineOuter m α = SkewGluing.translate v D := hv
  rw [e, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]

/-- Equal values of a `g`-periodic interior word at two port positions of the same offset. -/
theorem port_eq {W : ℕ → ℤ} {g c L : ℕ} (h : GPeriodicOn W g c L) (hL : 2 ≤ L) {j r : ℕ}
    (hj1 : 1 ≤ j) (hj : j < L) (hr : r ≤ c) (hcg : c < g) :
    W (j * g + r) = W (1 * g + r) := by
  have h1 : g ≤ j * g := Nat.le_mul_of_pos_left g (by omega)
  have h2 : j * g + g ≤ L * g := by
    have := Nat.mul_le_mul_right g (show j + 1 ≤ L by omega)
    rwa [Nat.succ_mul] at this
  have h3 : 2 * g ≤ L * g := Nat.mul_le_mul_right g hL
  refine eq_of_modEq_interior h (by omega) (by omega) (by omega) (by omega) ?_
  have e : ∀ n : ℕ, (n * g + r) % g = r % g := fun n => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  rw [e, e]

/-- The outer of a proper legal chart `χ` of period `g` and width `c < g` with nonempty mark,
whose parent `F` has boundary words that are `g`-periodic on the interior `c < k < L g`, is the
line of `L ≥ 2` cells. -/
theorem isLineOuter_of_ports {χ : Chart} (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty)
    {F : Diagram} (hF : χ.IsChartOf F) {g c L : ℕ} (hper : χ.ω.period = (g : ℤ))
    (hw : χ.ω.width = c) (hcg : c < g) (hL : 2 ≤ L) (hspD : span χ.D = L)
    (hA : GPeriodicOn (fun k => wordA F (k : ℤ)) g c L)
    (hB : GPeriodicOn (fun k => wordB F (k : ℤ)) g c L) : IsLineOuter χ.D L := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hχ
  have hl : MarkedInner.IsLegalNonempty χ.ω := ⟨hω, hW⟩
  obtain ⟨t0, ht0⟩ := hF
  have hP : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  have hpt : χ.ω.period.toNat = g := by rw [hper]; simp
  have hspP : span χ.parent = L * g + c := by
    have := MarkedInner.IsLegalNonempty.span_compose_nat hl hD
    rw [Chart.parent, this, hspD, hw, hpt]
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegalNonempty.exists_phases hl
  have hph' : χ.ω.HasPhases s t := Or.inr ⟨hW, hph⟩
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hwZ : χ.ω.widthZ = (c : ℤ) := by
    unfold MarkedInner.widthZ; rw [hw]
  rw [hwZ] at hs2 ht2
  obtain ⟨sN, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s)
  obtain ⟨tN, rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have hsc : sN ≤ c := by omega
  have htc : tN ≤ c := by omega
  have hports := hω.compose_ports hph' hD
  have hAF : ∀ n : ℕ, 1 ≤ n → n < span χ.parent → wordA F (n : ℤ) = wordA χ.parent (n : ℤ) := by
    intro n h1 h2
    rw [ht0]; exact wordA_translate hP t0 (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hBF : ∀ n : ℕ, 1 ≤ n → n < span χ.parent → wordB F (n : ℤ) = wordB χ.parent (n : ℤ) := by
    intro n h1 h2
    rw [ht0]; exact wordB_translate hP t0 (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hg1 : 1 ≤ g := by omega
  have hX : ∀ (r j : ℕ), r ≤ c → 1 ≤ j → j < L →
      Xw χ.parent ((j : ℤ) * g + r) = Xw χ.parent (((1 : ℕ) : ℤ) * g + r) := by
    intro r j hr hj hjL
    have h1 : g ≤ j * g := Nat.le_mul_of_pos_left g (by omega)
    have h2 : j * g + g ≤ L * g := by
      have := Nat.mul_le_mul_right g (show j + 1 ≤ L by omega)
      rwa [Nat.succ_mul] at this
    have h3 : 2 * g ≤ L * g := Nat.mul_le_mul_right g hL
    have ej : (j : ℤ) * g + r = ((j * g + r : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((1 : ℕ) : ℤ) * g + r = ((1 * g + r : ℕ) : ℤ) := by push_cast; ring
    rw [ej, e1, Xw_of_mem (by omega) (by rw [hspP]; exact_mod_cast (by omega : j * g + r < L * g + c)),
      Xw_of_mem (by omega) (by rw [hspP]; exact_mod_cast (by omega : 1 * g + r < L * g + c)),
      ← hBF _ (by omega) (by omega), ← hBF _ (by omega) (by omega)]
    exact port_eq hB hL hj hjL hr hcg
  have hY : ∀ (r j : ℕ), r ≤ c → 1 ≤ j → j < L →
      Yw χ.parent ((j : ℤ) * g + r) = Yw χ.parent (((1 : ℕ) : ℤ) * g + r) := by
    intro r j hr hj hjL
    have h1 : g ≤ j * g := Nat.le_mul_of_pos_left g (by omega)
    have h2 : j * g + g ≤ L * g := by
      have := Nat.mul_le_mul_right g (show j + 1 ≤ L by omega)
      rwa [Nat.succ_mul] at this
    have h3 : 2 * g ≤ L * g := Nat.mul_le_mul_right g hL
    have ej : (j : ℤ) * g + r = ((j * g + r : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((1 : ℕ) : ℤ) * g + r = ((1 * g + r : ℕ) : ℤ) := by push_cast; ring
    rw [ej, e1, Yw_of_mem (by omega) (by rw [hspP]; exact_mod_cast (by omega : j * g + r < L * g + c)),
      Yw_of_mem (by omega) (by rw [hspP]; exact_mod_cast (by omega : 1 * g + r < L * g + c)),
      ← hAF _ (by omega) (by omega), ← hAF _ (by omega) (by omega)]
    exact port_eq hA hL hj hjL hr hcg
  have hspDZ : (span χ.D : ℤ) = L := by rw [hspD]
  have hportj : ∀ j : ℕ, 1 ≤ j → j < L →
      (Xw χ.D j, Yw χ.D j) = (Xw χ.D ((1 : ℕ) : ℤ), Yw χ.D ((1 : ℕ) : ℤ)) := by
    intro j hj hjL
    have h1 := hports j (by omega) (by omega)
    have h2 := hports ((1 : ℕ) : ℤ) (by omega) (by omega)
    rw [← h1, ← h2]
    have a1 := hX sN j hsc hj hjL
    have a2 := hY tN j htc hj hjL
    have a3 := hX tN j htc hj hjL
    have a4 := hY sN j hsc hj hjL
    simp only [Chart.parent] at a1 a2 a3 a4
    rw [hper]
    generalize χ.ω.case = x
    cases x <;> simp only [portDecode, a1, a2, a3, a4]
  have hXD : ∀ k : ℕ, 1 ≤ k → k < L → wordB χ.D k = wordB χ.D 1 := by
    intro k h1 h2
    have := congrArg Prod.fst (hportj k h1 h2)
    simp only at this
    rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega)] at this
    simpa using this
  have hYD : ∀ k : ℕ, 1 ≤ k → k < L → wordA χ.D k = wordA χ.D 1 := by
    intro k h1 h2
    have := congrArg Prod.snd (hportj k h1 h2)
    simp only at this
    rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)] at this
    simpa using this
  exact isLineOuter_of_const_bits hD hL hspD hYD hXD

end SkewRibbonPeriod
