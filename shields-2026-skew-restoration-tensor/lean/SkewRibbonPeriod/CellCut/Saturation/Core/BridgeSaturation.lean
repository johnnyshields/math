-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeSaturation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeSaturation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeSaturation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.BridgeBoard
import SkewRibbonPeriod.CellCut.Saturation.Core.StripRecords
import SkewRibbonPeriod.CellCut.Saturation.Transport.BoardSaturation

/-!
# From vertex saturation to the bead-set implications of the cell cut

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`): the passage from `eq:vertex-saturation` and
`eq:physical-unit-transport` to the bead-set periodicity `eq:cell-mask-matching` and the strip
records `eq:strip-indicators`.

For a gap-0/1 board with last column label `0` and top row label `L + d + 1`, the retained-column
matching of `board_vertex_saturation`, the gate `L - 1`, `d + 1 ∉ Yr` and the unit transport on
the live window give `e ∈ Y ↔ e + L ∈ Y` and `L + e ∈ X ↔ e ∈ X` at every `0 ≤ e ≤ R = d + 1`
other than the two strip positions `f = [L ∈ Yr]` and `g = d + 1 - [d ∈ Yr]`, together with
`f < g ≤ R` and `g - f = m`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

open Classical in
/-- **The live window of the original board** (gate, interior matching, `f < g ≤ R`,
`g - f = m`), before unit transport. -/
theorem board_live {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hspan : X ⟨0, hs⟩ - Y ⟨s - 1, by omega⟩ = L + d + 1)
    (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
  :
    ((¬ RetVal X Y hs ((L : ℤ) - 1) ∧ ¬ RetVal X Y hs ((d : ℤ) + 1)) ∧
      ∀ u : ℤ, 0 < u → u < d → (RetVal X Y hs u ↔ RetVal X Y hs (u + L))) ∧
    endF (RetVal X Y hs) L < endG (RetVal X Y hs) d ∧ endG (RetVal X Y hs) d ≤ d + 1 ∧
      endG (RetVal X Y hs) d - endF (RetVal X Y hs) L = m := by
  obtain ⟨hsat, hgate0, hgate1⟩ := board_vertex_saturation hs hX hY hr hH hg hL hd hspan hY0 hlast
    hm hQ₀ hV hδ hder
  have hX0 : X ⟨0, hs⟩ = L + d + 1 := by omega
  have hint : ∀ u : ℤ, 0 < u → u < d → (RetVal X Y hs u ↔ RetVal X Y hs (u + L)) := by
    intro u hu1 hu2
    obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = d - u := ⟨(d - u).toNat, by omega⟩
    have h := hsat.1 e (by omega) (by omega)
    have h1 : ∀ y : ℤ, (X ⟨0, hs⟩ - 1 - y = (e : ℤ)) ↔ (y = u + L) := by intro y; omega
    have h2 : ∀ y : ℤ, (X ⟨0, hs⟩ - 1 - y = (e : ℤ) + L) ↔ (y = u) := by intro y; omega
    simp only [h1, h2] at h
    exact h.symm
  have hcount : m + (if RetVal X Y hs (d : ℤ) then 1 else 0) +
      (if RetVal X Y hs (L : ℤ) then 1 else 0) = d + 1 := by
    have h3 : ∀ y : ℤ, (X ⟨0, hs⟩ - 1 - y = (L : ℤ)) ↔ (y = d) := by intro y; omega
    have h4 : ∀ y : ℤ, (X ⟨0, hs⟩ - 1 - y = (d : ℤ)) ↔ (y = L) := by intro y; omega
    have := hsat.2
    simp only [h3, h4] at this
    unfold RetVal
    convert this
  have hF : endF (RetVal X Y hs) L = if RetVal X Y hs (L : ℤ) then 1 else 0 := rfl
  have hG : endG (RetVal X Y hs) d = d + 1 - if RetVal X Y hs (d : ℤ) then 1 else 0 := rfl
  have h2X : 2 ≤ X ⟨0, hs⟩ := by omega
  refine ⟨⟨⟨hgate0, hgate1⟩, hint⟩, ?_, ?_, ?_⟩
  · rw [hF, hG]; split_ifs at hcount ⊢ <;> omega
  · rw [hG]; omega
  · rw [hF, hG]; split_ifs at hcount ⊢ <;> omega

open Classical in
/-- **Bead-set periodicity of the original board.** -/
theorem board_bead_sets {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hspan : X ⟨0, hs⟩ - Y ⟨s - 1, by omega⟩ = L + d + 1)
    (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
    :
    ((¬ RetVal X Y hs ((L : ℤ) - 1) ∧ ¬ RetVal X Y hs ((d : ℤ) + 1)) ∧
      ∀ u : ℤ, 0 < u → u < d → (RetVal X Y hs u ↔ RetVal X Y hs (u + L))) ∧
    endF (RetVal X Y hs) L < endG (RetVal X Y hs) d ∧ endG (RetVal X Y hs) d ≤ d + 1 ∧
      endG (RetVal X Y hs) d - endF (RetVal X Y hs) L = m ∧
      ∀ e : ℕ, e ≤ d + 1 → e ≠ endF (RetVal X Y hs) L → e ≠ endG (RetVal X Y hs) d →
        ((endF (RetVal X Y hs) L : ℤ) < e → (e : ℤ) < (endG (RetVal X Y hs) d : ℤ) →
          (ZeroEdge X Y e ↔ ZeroEdge X Y (e + L))) →
        ((∃ j, Y j = e) ↔ ∃ j, Y j = e + L) ∧ ((∃ i, X i = L + e) ↔ ∃ i, X i = e) := by
  obtain ⟨⟨⟨hgate0, hgate1⟩, hint⟩, hfg, hgR, hgf⟩ :=
    board_live hs hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder
  have hX0 : X ⟨0, hs⟩ = L + d + 1 := by omega
  have h2X : 2 ≤ X ⟨0, hs⟩ := by omega
  refine ⟨⟨⟨hgate0, hgate1⟩, hint⟩, hfg, hgR, hgf, ?_⟩
  · intro e he hef heg hZtr
    have key := bridge_sets (L := L) (d := d) hL hd (RetVal X Y hs) (ZeroEdge X Y)
      ((retVal_iff hs 0).mpr (Or.inl hY0))
      (fun v hv => zeroEdge_pos hs hY hY0 hv)
      (fun v hv => by have := retVal_range hs hX hY hY0 h2X hv; omega)
      (fun v hv => by have := zeroEdge_le hs hX hv; omega)
      hint hgate0 hgate1
      (fun v h1 h2 => retVal_zeroEdge_disjoint hs hY hY0 h1 h2)
      (fun v h1 h2 h3 => zeroEdge_retVal_pred_false hs hX hY0 h1 h2 h3)
      (e : ℤ) (by omega) (by omega) (by omega) (by omega) hZtr
    have eY := exists_Y_iff hs hg
    have eX := exists_X_iff hs hY hY0 hg
    constructor
    · rw [eY, eY]; exact_mod_cast key.1
    · rw [eX, eX, hX0]
      have := key.2
      have c1 : ((L : ℤ) + e) = e + L := by ring
      rw [c1]
      exact this

open Classical in
/-- **Exactly one strip at `f = 0`.**  When `L ∉ Yr`, the strip record at position `0` is decided
by the common beta `L`: an inner strip if `L` is not a column label, an outer strip if it is a
row label. -/
theorem one_strip_f0 {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ}
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hX0 : X ⟨0, hs⟩ = L + d + 1) (hgate0 : ¬ RetVal X Y hs ((L : ℤ) - 1))
    (hf : ¬ RetVal X Y hs (L : ℤ)) :
    (InnerStrip L Y 0 ∧ ¬ OuterStrip L X 0) ∨ (OuterStrip L X 0 ∧ ¬ InnerStrip L Y 0) := by
  have hY00 : ∃ j, Y j = ((0 : ℕ) : ℤ) := ⟨_, by simpa using hY0⟩
  have hXnn : ¬ ∃ k, X k = ((0 : ℕ) : ℤ) := by
    rintro ⟨k, hk⟩
    have h1 := hr k
    have h2 : 0 ≤ Y k := by
      have : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ Y k :=
        hY.antitone (by rw [Fin.le_def]; simp only; have := k.2; omega)
      omega
    simp at hk; omega
  have eY := exists_Y_iff hs hg ((0 : ℕ) + L : ℤ)
  have eX := exists_X_iff hs hY hY0 hg (((L : ℕ) + (0 : ℕ) : ℕ) : ℤ)
  by_cases hz : ZeroEdge X Y (L : ℤ)
  · right
    refine ⟨⟨?_, hXnn⟩, fun ⟨_, hn⟩ => hn ?_⟩
    · apply eX.mpr
      right; left; simpa using hz
    · apply eY.mpr; right; simpa using hz
  · left
    refine ⟨⟨hY00, fun ⟨k, hk⟩ => ?_⟩, fun ⟨⟨i, hi⟩, _⟩ => ?_⟩
    · have := eY.mp ⟨k, by simpa using hk⟩
      simp only [Nat.cast_zero, zero_add] at this
      tauto
    · have := eX.mp ⟨i, by simpa using hi⟩
      try simp only [add_zero] at this
      rcases this with h | h | ⟨h, hne⟩
      · omega
      · exact hz h
      · exact hgate0 (by simpa using h)

open Classical in
/-- **Exactly one strip at `f = 1`.**  When `L ∈ Yr`, the row `L + 1` is a label (the row under the
gap-one edge at `L`), `L + 1` is not a common beta, and the interior matching decides the rest:
an outer strip at `1` if `1` is not a common beta, an inner strip if it is. -/
theorem one_strip_f1 {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s) (hX : StrictAnti X)
    (hY : StrictAnti Y)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hX0 : X ⟨0, hs⟩ = L + d + 1)
    (hint : ∀ u : ℤ, 0 < u → u < d → (RetVal X Y hs u ↔ RetVal X Y hs (u + L)))
    (hf : RetVal X Y hs (L : ℤ)) (hdd : d = 1 → ¬ RetVal X Y hs (d : ℤ)) :
    (InnerStrip L Y 1 ∧ ¬ OuterStrip L X 1) ∨ (OuterStrip L X 1 ∧ ¬ InnerStrip L Y 1) := by
  have eY := exists_Y_iff hs hg
  have eX := exists_X_iff hs hY hY0 hg
  have hnZL : ¬ ZeroEdge X Y ((L : ℤ) + 1) := fun hz =>
    zeroEdge_retVal_pred_false hs hX hY0 hz (by simpa using hf) (by omega)
  have hXL : ∃ i, X i = (L : ℤ) + 1 := by
    apply (eX _).mpr; right; right
    exact ⟨by simpa using hf, by omega⟩
  have hX1 : (∃ i, X i = ((1 : ℕ) : ℤ)) ↔ ZeroEdge X Y 1 := by
    rw [eX]
    constructor
    · rintro (h | h | ⟨_, h⟩)
      · omega
      · exact h
      · exact absurd rfl h
    · intro h; right; left; exact h
  have hYL : (∃ j, Y j = ((1 : ℕ) : ℤ) + L) ↔ RetVal X Y hs (1 + L) ∨ ZeroEdge X Y (1 + L) := by
    simpa using eY (1 + (L : ℤ))
  have hY1 : (∃ j, Y j = ((1 : ℕ) : ℤ)) ↔ RetVal X Y hs 1 ∨ ZeroEdge X Y 1 := by
    simpa using eY 1
  have hRet : RetVal X Y hs 1 ↔ RetVal X Y hs (1 + L) := by
    by_cases hd2 : 2 ≤ d
    · exact hint 1 (by omega) (by omega)
    · have : d = 1 := by omega
      subst this
      have := hdd rfl
      constructor
      · intro h; exact absurd (by simpa using h) this
      · intro h; exfalso
        have := (retVal_range hs hX hY hY0 (by omega) h).2
        omega
  have hnZ1R : ZeroEdge X Y 1 → ¬ RetVal X Y hs 1 := fun hz hr1 =>
    retVal_zeroEdge_disjoint hs hY hY0 hr1 hz
  by_cases hz : ZeroEdge X Y 1
  · left
    refine ⟨⟨hY1.mpr (Or.inr hz), ?_⟩, fun ⟨_, hn⟩ => hn (hX1.mpr hz)⟩
    rintro ⟨j, hj⟩
    rcases hYL.mp ⟨j, hj⟩ with h | h
    · exact hnZ1R hz (hRet.mpr h)
    · rw [add_comm] at h; exact hnZL h
  · right
    refine ⟨⟨⟨_, hXL.choose_spec⟩, fun ⟨k, hk⟩ => hz (hX1.mp ⟨k, hk⟩)⟩, ?_⟩
    rintro ⟨⟨j, hj⟩, hn⟩
    rcases hY1.mp ⟨j, hj⟩ with h | h
    · exact hn (hYL.mpr (Or.inl (hRet.mp h)))
    · exact hz h

open Classical in
/-- **The cell cut from vertex saturation.**  A gap-0/1 board with last column label `0`, top row
label `L + d + 1`, the vertex-saturation identity `V_L Q_C = m Q_0` with `Q_0` integral of top
derivative `h_1^c`, the gate at `L - 1` and `d + 1`, the unit transport on the live window, and
the strip record at `f = 1` when `f = 1` (at `f = 0` the record is automatic) yields the connected
predecessor of `thm:cell-cut`. -/
theorem cell_cut_of_saturation {m' : ℕ} {X Y : Fin (m' + 1) → ℤ} (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin (m' + 1), j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin (m' + 1), k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨m', Nat.lt_succ_self m'⟩ = 0)
    (hspan : X ⟨0, Nat.succ_pos m'⟩ - Y ⟨(m' + 1) - 1, by omega⟩ = L + d + 1)
    (hlast : m' + 1 = 1 → ∀ i : Fin (m' + 1), Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
    (hZtr : ∀ e : ℤ, (endF (RetVal X Y (Nat.succ_pos m')) L : ℤ) < e →
      e < (endG (RetVal X Y (Nat.succ_pos m')) d : ℤ) →
      (ZeroEdge X Y e ↔ ZeroEdge X Y (e + L)))
    (hvars : ∀ k : ℕ+, (d + 1) < (k : ℕ) → MvPolynomial.degreeOf k Q₀ = 0)
    (r : ℕ) (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : SkewGluing.Profile n),
      Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
      MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) ((-1) ^ n * J.schur) =
        (MvPolynomial.X 1 : Lam) ^ ((gapOne X Y).card - r) ∧ r ≤ (gapOne X Y).card ∧
      J.xi 0 - J.zeta (Fin.last n) = ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) := by
  have hs : 1 ≤ m' + 1 := Nat.succ_pos m'
  have hY0' : Y ⟨(m' + 1) - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0 := by simpa using hY0
  obtain ⟨⟨⟨hgate0, hgate1⟩, hintS⟩, hfg, hgR, hgf, hbits⟩ := board_bead_sets hs hX hY hr hH hg hL hd hY0' hspan hlast hm
    hQ₀ hV hδ hder
  have hX0 : X ⟨0, hs⟩ = L + d + 1 := by
    have : Y ⟨(m' + 1) - 1, by omega⟩ = 0 := hY0'
    omega
  set f := endF (RetVal X Y hs) L with hfdef
  set g := endG (RetVal X Y hs) d with hgdef
  have hY' : ∀ j, 0 ≤ Y j := by
    intro j
    have : Y ⟨m', Nat.lt_succ_self m'⟩ ≤ Y j :=
      hY.antitone (by rw [Fin.le_def]; simp only; have := j.2; omega)
    omega
  have hXL : ∀ i, X i - L ≤ (d + 1 : ℕ) := by
    intro i
    have : X i ≤ X ⟨0, hs⟩ := hX.antitone (by rw [Fin.le_def]; simp only; omega)
    push_cast; omega
  have hone : (InnerStrip L Y f ∧ ¬ OuterStrip L X f) ∨ (OuterStrip L X f ∧ ¬ InnerStrip L Y f) := by
    have hf01 : f = 0 ∨ f = 1 := by
      by_cases hy : RetVal X Y hs (L : ℤ) <;> simp [hfdef, endF, hy]
    rcases hf01 with h0 | h1
    · have hfL : ¬ RetVal X Y hs (L : ℤ) := by
        intro hy; rw [hfdef] at h0; unfold endF at h0; simp [hy] at h0
      rw [h0]
      exact one_strip_f0 hs hY hr hg hY0' hX0 hgate0 hfL
    · rw [h1]
      have hfL : RetVal X Y hs (L : ℤ) := by
        by_contra hn; rw [hfdef] at h1; unfold endF at h1; simp [hn] at h1
      refine one_strip_f1 hs hX hY hg (by omega) hd hY0' hX0 hintS hfL (fun hd1 hy => ?_)
      have : endG (RetVal X Y hs) d = d := by
        unfold endG; simp [hy]
      omega
  have hmeq : g - f = m := hgf
  have hVg : weightDer L (boardQ X Y) = ((g - f : ℕ) : ℚ) • Q₀ := by rw [hmeq]; exact hV
  have hR2 : 2 ≤ ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) := by
    have e : ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) = d + 1 := by simp [Nat.toPNat]
    omega
  have := cell_cut_of_records (R := d + 1) (f := f) (g := g) (by omega) X Y hX.injective
    hY.injective hY' hXL hfg hgR Q₀
    (fun e he hef heg => (hbits e he hef heg (fun h1 h2 => hZtr e h1 h2)).1)
    (fun e he hef heg => (hbits e he hef heg (fun h1 h2 => hZtr e h1 h2)).2)
    hone hVg (Nat.toPNat (d + 1) (by omega)) hR2 (fun k hk => hvars k (by
      have e : ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) = d + 1 := by
        simp [Nat.toPNat]
      rw [e] at hk; exact hk))
    (gapOne X Y).card r hder hval1 hval2
  exact this

end SkewRibbonPeriod
