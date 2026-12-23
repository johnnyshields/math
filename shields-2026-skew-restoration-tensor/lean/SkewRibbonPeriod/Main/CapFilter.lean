-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/CapFilter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/CapFilter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/CapFilter.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.CapProfile

/-!
# The end-pole filter on the cap and return windows

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `tab:cap-signs` and the proof of `thm:scalar-synchronization`: "The end-pole
filter excludes added upper return units above `σ` and added lower return units below `τ`").

A surviving shift touching a cap is a discrepancy between a cap window and the return window at
the smaller period `q`, in the relative coordinates `v ∈ [0, c]` of `Response`: rows of the lower
return `I_L = lowRowsOf S q c` against the lower cap rows `I₋`, upper cap rows `U_cap` against the
upper return `I_R = refRowsOf S q c`, lower cap columns `V_cap` against `C_L = lowColsOf S q c`, and
the upper return columns `C_R = refColsOf S q c` against the upper cap columns `C₊`.  The four
filter conditions on the beta lists follow from the same conditions on these windows
(`lowRowsAbove_of_window`, `upRowsBelow_of_window`, `lowColsAbove_of_window`,
`upColsBelow_of_window`), and `capFilterStatement_of_windows` derives `CapFilterStatement` from
`CapWindowFilter`, the window form of `prop:clocks` and `thm:end-filter` on the actual comparison.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

section Windows

variable {S : Diagram} (hS : IsConnectedSkew S) {q : ℕ} {c M σ τ : ℤ}
  (hq : 0 < q) (hc : 0 < c) (hspan : (span S : ℤ) = M + c) (hcM : c + q ≤ M)

include hS

theorem mem_flagI_of_xi (i) (h1 : 1 ≤ (cellProfile S).2.xi i)
    (h2 : (cellProfile S).2.xi i < span S) : (cellProfile S).2.xi i ∈ flagI S := by
  refine mem_flagI.mpr ⟨h1, h2, ?_⟩
  rw [wordB_eq_ind hS h1 h2, ite_eq_left ⟨i, rfl⟩]

theorem exists_xi_of_flagI {k : ℤ} (h : k ∈ flagI S) : ∃ i, (cellProfile S).2.xi i = k := by
  obtain ⟨h1, h2, h3⟩ := mem_flagI.mp h
  rw [wordB_eq_ind hS h1 h2] at h3
  by_contra hn
  rw [ite_eq_right hn] at h3
  exact absurd h3 (by norm_num)

theorem mem_flagC_of_zeta (j) (h1 : 1 ≤ (cellProfile S).2.zeta j)
    (h2 : (cellProfile S).2.zeta j < span S) : (cellProfile S).2.zeta j ∈ flagC S := by
  refine mem_flagC.mpr ⟨h1, h2, ?_⟩
  rw [wordA_eq_ind hS h1 h2, ite_eq_left ⟨j, rfl⟩]

theorem exists_zeta_of_flagC {k : ℤ} (h : k ∈ flagC S) : ∃ j, (cellProfile S).2.zeta j = k := by
  obtain ⟨h1, h2, h3⟩ := mem_flagC.mp h
  rw [wordA_eq_ind hS h1 h2] at h3
  by_contra hn
  rw [ite_eq_right hn] at h3
  exact absurd h3 (by norm_num)

include hq hc hspan hcM

/-- **Lower rows.**  An added lower return row lies above `τ`. -/
theorem lowRowsAbove_of_window
    (hw : ∀ v, v ∈ lowRowsOf S q c → v ∉ Iminus S c → τ < v) :
    LowRowsAbove (cellProfile S).2 q c τ := by
  intro r h0 hf hle
  apply hw
  · refine mem_window.mpr ⟨?_, by omega, by omega⟩
    rw [show (q : ℤ) + ((cellProfile S).2.xi r - q) = (cellProfile S).2.xi r by ring]
    exact mem_flagI_of_xi hS r (by omega) (by omega)
  · intro hm
    obtain ⟨hm, -, -⟩ := mem_window.mp hm
    obtain ⟨i, hi⟩ := exists_xi_of_flagI hS hm
    exact hf i (by rw [hi]; ring)

omit hc hcM in
/-- **Upper rows.**  A missing upper cap row lies at or below `σ`. -/
theorem upRowsBelow_of_window
    (hw : ∀ v, v ∈ Ucap S c → v ∉ refRowsOf S q c → v ≤ σ) :
    UpRowsBelow (cellProfile S).2 q M σ := by
  intro r h0 hf hle
  have htop := xi_le_span hS r
  apply hw
  · rcases (show (cellProfile S).2.xi r = span S ∨ (cellProfile S).2.xi r < span S by omega)
      with he | hlt
    · rw [he, hspan, show M + c - M = c by ring]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (mem_window.mpr ⟨?_, by omega, by omega⟩)
      rw [show (span S : ℤ) - c + ((cellProfile S).2.xi r - M) = (cellProfile S).2.xi r by omega]
      exact mem_flagI_of_xi hS r (by omega) hlt
  · intro hm
    obtain ⟨hm, -, -⟩ := mem_window.mp hm
    obtain ⟨i, hi⟩ := exists_xi_of_flagI hS hm
    exact hf i (by rw [hi]; omega)

omit hc in
/-- **Lower columns.**  A missing lower cap column lies at or above `τ`. -/
theorem lowColsAbove_of_window
    (hw : ∀ v, v ∈ Vcap S c → v ∉ lowColsOf S q c → τ ≤ v) :
    LowColsAbove (cellProfile S).2 q c τ := by
  intro c' h0 hf hle
  have hz := zeta_nonneg S c'
  apply hw
  · rcases (show (cellProfile S).2.zeta c' = 0 ∨ 1 ≤ (cellProfile S).2.zeta c' by omega)
      with he | h1
    · rw [he]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (mem_window.mpr ⟨?_, by omega, by omega⟩)
      rw [zero_add]
      exact mem_flagC_of_zeta hS c' h1 (by omega)
  · intro hm
    obtain ⟨hm, -, -⟩ := mem_window.mp hm
    obtain ⟨j, hj⟩ := exists_zeta_of_flagC hS hm
    exact hf j (by rw [hj]; ring)

/-- **Upper columns.**  An added upper return column lies below `σ`. -/
theorem upColsBelow_of_window
    (hw : ∀ v, v ∈ refColsOf S q c → v ∉ Cplus S c → v < σ) :
    UpColsBelow (cellProfile S).2 q M σ := by
  intro c' h0 hf hle
  obtain ⟨i, hi⟩ := h0
  have htop := xi_le_span hS i
  apply hw
  · refine mem_window.mpr ⟨?_, by omega, by omega⟩
    rw [show (span S : ℤ) - q - c + ((cellProfile S).2.zeta c' + q - M) =
      (cellProfile S).2.zeta c' by omega]
    exact mem_flagC_of_zeta hS c' (by omega) (by omega)
  · intro hm
    obtain ⟨hm, h1, h2⟩ := mem_window.mp hm
    obtain ⟨j, hj⟩ := exists_zeta_of_flagC hS hm
    exact hf j (by rw [hj]; omega)

end Windows

/-- The window form of the filter in state `10`: added lower return rows above `τ`, missing upper
cap rows at or below `σ`. -/
def RowWindows (S : Diagram) (q : ℕ) (c σ τ : ℤ) : Prop :=
  (∀ v, v ∈ lowRowsOf S q c → v ∉ Iminus S c → τ < v) ∧
    ∀ v, v ∈ Ucap S c → v ∉ refRowsOf S q c → v ≤ σ

/-- The window form of the filter in state `01`: missing lower cap columns at or above `τ`, added
upper return columns below `σ`. -/
def ColWindows (S : Diagram) (q : ℕ) (c σ τ : ℤ) : Prop :=
  (∀ v, v ∈ Vcap S c → v ∉ lowColsOf S q c → τ ≤ v) ∧
    ∀ v, v ∈ refColsOf S q c → v ∉ Cplus S c → v < σ

/-- The window form of the filter in state `00`: added lower return rows above `τ`, added upper
return columns below `σ`. -/
def OrdWindows (S : Diagram) (q : ℕ) (c σ τ : ℤ) : Prop :=
  (∀ v, v ∈ lowRowsOf S q c → v ∉ Iminus S c → τ < v) ∧
    ∀ v, v ∈ refColsOf S q c → v ∉ Cplus S c → v < σ

open Response in
/-- **`prop:clocks` and `thm:end-filter` on the actual comparison, on the windows.**  At the cap
profile of the source, either the competing chart is mixed and the filter holds on the row windows
(state `10`) or on the column windows (state `01`), or the ordinary clocked zero holds at
`λ = a + σ - τ`, `a = L g - q`, with the filter on the state-`00` windows, on the source or, for a
negative clock, on its whole antitransposition. -/
def CapWindowFilter : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    ∀ σ τ : ℤ, 0 ≤ σ → σ ≤ r → 0 ≤ τ → τ ≤ r →
    CapProfile (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ →
    (χ'.ω.case.IsMixed ∧ RowWindows F (B * g) r σ τ) ∨
    (χ'.ω.case.IsMixed ∧ ColWindows F (B * g) r σ τ) ∨
    (clockDer (B * g) (((((L * g : ℕ) : ℤ) - (B * g : ℕ) + σ) - τ : ℤ) : ℚ)
        (cellProfile F).2.schur = 0 ∧ OrdWindows F (B * g) r σ τ) ∨
    (clockDer (B * g) (((((L * g : ℕ) : ℤ) - (B * g : ℕ) + σ) - τ : ℤ) : ℚ)
        (cellProfile (antitranspose F)).2.schur = 0 ∧ OrdWindows (antitranspose F) (B * g) r σ τ)

/-- **The filter on the beta lists from the filter on the windows.** -/
theorem capFilterStatement_of_windows (h : CapWindowFilter) : CapFilterStatement := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg σ τ hσ0 hσc
    hτ0 hτc hpr
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hAc := isConnectedSkew_antitranspose hFc
  have hAL := two_A_le_L c hpA hspan hrg
  have hq : 0 < B * g := Nat.mul_pos (by omega) (by omega)
  have hc : (0 : ℤ) < r := by exact_mod_cast hr0
  have hsF : (span F : ℤ) = ((L * g : ℕ) : ℤ) + r := by rw [hspan]; push_cast; ring
  have hsA : (span (antitranspose F) : ℤ) = ((L * g : ℕ) : ℤ) + r := by
    rw [span_antitranspose]; exact hsF
  have hcM : (r : ℤ) + ((B * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by omega)
    push_cast; nlinarith
  rcases h c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg σ τ hσ0 hσc hτ0 hτc hpr with
    ⟨hm, w1, w2⟩ | ⟨hm, w1, w2⟩ | ⟨h0, w1, w2⟩ | ⟨h0, w1, w2⟩
  · exact Or.inl ⟨hm, lowRowsAbove_of_window hFc hq hc hsF hcM w1,
      upRowsBelow_of_window hFc hq hsF w2⟩
  · exact Or.inr (Or.inl ⟨hm, lowColsAbove_of_window hFc hq hsF hcM w1,
      upColsBelow_of_window hFc hq hc hsF hcM w2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, lowRowsAbove_of_window hFc hq hc hsF hcM w1,
      upColsBelow_of_window hFc hq hc hsF hcM w2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, lowRowsAbove_of_window hAc hq hc hsA hcM w1,
      upColsBelow_of_window hAc hq hc hsA hcM w2⟩))

/-- **`thm:main`**, with the cap signs reduced to the window filter of the actual comparison. -/
theorem period_rigidity_capWindows (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_capFilter hRC hNL hZ1 hZ2 hTwo hOne hSync
    (capFilterStatement_of_windows hCW) hJ hline hs hn hF hH hpq hD

/-- **`thm:main`** over the whole-indicator reduction, with the cap signs reduced to the window
filter of the actual comparison. -/
theorem period_rigidity_indicator_capWindows (hRC : RibbonClassification) (hNL : NoncellCoreLift)
    (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hFr : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hW : IndicatorWhole)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_indicator_capFilter hRC hNL hZ1 hZ2 hFr hT hW hR hSync
    (capFilterStatement_of_windows hCW) hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
