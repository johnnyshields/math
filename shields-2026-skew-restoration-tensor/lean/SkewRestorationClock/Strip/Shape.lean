/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Shape.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Formula
import SkewRestorationClock.Grid.Extension

/-!
# The trial strip has the shape used by `lem:extension`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`, `eq:signals`) as consumed by «Calibration on the pitch grid» (`lem:extension`).

For a legal mark `ω`, a connected outer `A` of span `M` (the mate's outer), a row outer `R` of span
`N > M` and a coarse series `lc` with `lc(0) = 1`, the trial signal `uT = γ lc(z^p)`,
`γ = U_{R ∘ L}`, has `Grid.StripShape` for the mate `A ∘_ω E`, on every interval of blocks
`[a, a + l]` with `0 < a` and `a + l < M`:

* the port values `a₀ lc_b` and `b₀ [c lc]_b`, `c_i = σ_i / σ_0`, `a₀` and `b₀` the entries of the
  row strip at the two ports;
* the port holes of the mate are the flags `Y_A`, `X_A` of the coarse child `[a, a + l]`;
* every other hole of the mate in `[a p, (a + l) p + w]` is a zero of the trial at the position and
  at all its shifts down by multiples of `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

/-- The label of the signal `U` (`false`, label `Y`) or `V` (`true`, label `X`). -/
def boolLabel : Bool → Label
  | true => .X
  | false => .Y

theorem boolLabel_decide (ℓ : Label) : boolLabel (decide (ℓ = .X)) = ℓ := by
  cases ℓ <;> simp [boolLabel]

theorem eq_decide_of_boolLabel {τ : Bool} {ℓ : Label} (h : boolLabel τ = ℓ) :
    τ = decide (ℓ = .X) := by
  cases τ <;> cases ℓ <;> simp_all [boolLabel]

theorem gain_diag (B : Diagram) (G : LambdaField⟦X⟧) (τ : Bool) :
    gain jtSeries τ * (diagU B * G) = diagSignal B (boolLabel τ) * G := by
  cases τ
  · simp [gain, boolLabel, diagSignal]
  · simp only [gain, boolLabel, diagSignal]; ring

/-- A position of the selected square of `B` is a hole exactly where the support label
vanishes. -/
theorem holeAt_iff_support {B : Diagram} (hB : IsConnectedSkew B) (τ : Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < span B) :
    holeAt (Finset.univ.image (Prof.properCol (cellProfile B).2))
      (Finset.univ.image (Prof.properRow (cellProfile B).2)) τ k ↔
      support (wordX B) (wordY B) (boolLabel τ) k = 0 := by
  have hcw := closedWord_wordX_wordY hB
  have hspan : Prof.span (cellProfile B).2 = span B := span_cellProfile hB
  cases τ
  · simp only [holeAt, boolLabel, support]
    constructor
    · rintro ⟨h, hk0, hnot⟩
      have hn : ¬ (wordY (cellProfile B).2.cells k = 1 ∧
          (⟨k, h⟩ : Fin (Prof.span (cellProfile B).2 + 1)) ≠ 0) := fun hh =>
        hnot ((mem_properCol_iff _ _).mpr hh)
      have hy : ¬ wordY B k = 1 := fun e =>
        hn ⟨by rw [← wordY_cellProfile hB k]; exact e, fun e' => by
          have := congrArg Fin.val e'; simp at this; omega⟩
      rcases (hcw.binary_le (k := k) (by omega)).2 with h | h
      · exact h
      · exact absurd h hy
    · intro hy
      refine ⟨by omega, by omega, ?_⟩
      rw [mem_properCol_iff]
      rintro ⟨h1, -⟩
      have h1' : wordY B k = 1 := by rw [wordY_cellProfile hB k]; exact h1
      omega
  · simp only [holeAt, boolLabel, support]
    constructor
    · rintro ⟨h, hI⟩
      have := ((mem_properRow_iff (cellProfile B).2 ⟨k, h⟩).mp hI).1
      rw [← wordX_cellProfile hB k] at this
      omega
    · intro hx
      have hx' : wordX B k = 1 := by omega
      refine ⟨by omega, (mem_properRow_iff (cellProfile B).2 _).mpr ⟨?_, ?_⟩⟩
      · simpa [wordX_cellProfile hB k] using hx'
      · intro e
        have := congrArg Fin.val e
        simp only [Fin.val_last] at this
        omega

variable {ω : MarkedInner} {s t p : ℕ}

theorem phases_lt (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s t) :
    s < p ∧ t < p := by
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, -, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  constructor
  · have : (s : ℤ) < p := by rw [← hp]; exact lt_of_le_of_lt hs1 hwp
    exact_mod_cast this
  · have : (t : ℤ) < p := by rw [← hp]; exact lt_of_le_of_lt ht1 hwp
    exact_mod_cast this

/-- **The trial strip has the shape consumed by `lem:extension`.** See the module header. -/
theorem stripShape_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {M N a l : ℕ} (hspA : span A = M) (hspR : span R = N) (hMN : M < N) (ha : 0 < a)
    (hal : a + l < M) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {lc c : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) :
    StripShape jtSeries (diagU (ω.compose R) * gridExpand p lc)
      (holeAt (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)))
      p s t a l ω.width (decide (yPortLabel ω.case = .X)) (decide (xPortLabel ω.case = .X))
      ((Finset.range (l + 1)).filter fun j => wordY A (a + j) = 1)
      ((Finset.range (l + 1)).filter fun j => wordX A (a + j) = 1) c lc
      (coeff t (diagSignal (ω.compose R) (yPortLabel ω.case)))
      (coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) := by
  have hp0 : 0 < p := by omega
  obtain ⟨hsp, htp⟩ := phases_lt hω hp hph
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hcwA := closedWord_wordX_wordY hA
  have hMp : (a + l + 1) * p ≤ M * p := Nat.mul_le_mul_right p hal
  have hNp : (M + 1) * p ≤ N * p := Nat.mul_le_mul_right p hMN
  have hw : ω.width < p := by
    obtain ⟨-, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  have hy1 : boolLabel (decide (yPortLabel ω.case = .X)) = yPortLabel ω.case := boolLabel_decide _
  have hx1 : boolLabel (decide (xPortLabel ω.case = .X)) = xPortLabel ω.case := boolLabel_decide _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- first port
    intro b hb
    rw [gain_diag, hy1, coeff_mul_gridExpand_first hp0 _ lc b t htp]
    intro i hi1 hib
    refine diagSignal_eq_zero hC' _ (by have := Nat.mul_pos (by omega : 0 < i) hp0; omega) ?_ ?_
    · have : i * p + t < (i + 1) * p := by simp only [Nat.add_mul, Nat.one_mul]; omega
      have : (i + 1) * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have := (compose_signals hω hp hph hR (j := i) (by omega)).1
      rw [this]
      exact hRrow i hi1 (by omega)
  · intro b hb
    rw [gain_diag, hx1, coeff_mul_gridExpand_second hp0 _ lc c b s hsp hσ hHc]
  · intro j hj
    have hk : (a + j) * p + t < span (ω.compose A) := by
      have : (a + j + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      have : (a + j) * p + t < (a + j + 1) * p := by simp only [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hk1 : 1 ≤ (a + j) * p + t := by
      have := Nat.mul_pos (by omega : 0 < a + j) hp0; omega
    rw [holeAt_iff_support hC _ hk1 hk, hy1,
      (compose_signals hω hp hph hA (j := a + j) (by omega)).1]
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    constructor
    · intro h _; omega
    · intro h
      rcases (hcwA.binary_le (k := a + j) (by omega)).2 with h' | h'
      · exact h'
      · exact absurd h' (h (by omega))
  · intro j hj
    have hk : (a + j) * p + s < span (ω.compose A) := by
      have : (a + j + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      have : (a + j) * p + s < (a + j + 1) * p := by simp only [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hk1 : 1 ≤ (a + j) * p + s := by
      have := Nat.mul_pos (by omega : 0 < a + j) hp0; omega
    rw [holeAt_iff_support hC _ hk1 hk, hx1,
      (compose_signals hω hp hph hA (j := a + j) (by omega)).2]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h; exact ⟨by omega, by omega⟩
    · intro h; omega
  · -- fixed holes persist under shifts
    intro τ k hk1' hk2 hhole hn1 hn2 i hi
    obtain ⟨j, r, hr, hkjr⟩ : ∃ j r, r < p ∧ k = j * p + r :=
      ⟨k / p, k % p, Nat.mod_lt _ hp0, by rw [mul_comm]; exact (Nat.div_add_mod k p).symm⟩
    have hjdiv : k / p = j := by
      rw [hkjr, Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hr, zero_add]
    have hmodk : k % p = r := by
      rw [hkjr, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hja : a ≤ j := by
      by_contra hno
      have : (j + 1) * p ≤ a * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul] at this
      omega
    have hjl : j ≤ a + l := by
      by_contra hno
      have : (a + l + 1) * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul] at hMp this
      omega
    have hkM : k < M * p := by
      rw [Nat.add_mul] at hMp
      omega
    have hkspan : k < span (ω.compose A) := by omega
    have hk1 : 1 ≤ k := by
      have := Nat.mul_pos ha hp0; omega
    have hsup := (holeAt_iff_support hC τ hk1 hkspan).mp hhole
    have hport : (boolLabel τ, r) ∉ portSlots ω.case s t := by
      rw [portSlots_eq_labels]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      constructor
      · rintro ⟨hl, hrt⟩
        apply hn1 (j - a) (by omega)
        refine ⟨?_, by rw [show a + (j - a) = j by omega, ← hrt]; exact hkjr⟩
        exact eq_decide_of_boolLabel hl
      · rintro ⟨hl, hrs⟩
        apply hn2 (j - a) (by omega)
        refine ⟨?_, by rw [show a + (j - a) = j by omega, ← hrs]; exact hkjr⟩
        exact eq_decide_of_boolLabel hl
    have hzero : ∀ i'', i'' ≤ j →
        coeff (i'' * p + r) (diagSignal (ω.compose R) (boolLabel τ)) = 0 := by
      intro i'' hi''
      have hq : i'' * p + r < M * p := by
        have := Nat.mul_le_mul_right p hi''
        omega
      have hmod' : (i'' * p + r) % p = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have hfix := support_compose_fixed hω hp hf hph hA hR (by omega) (k := i'' * p + r)
        (by rw [hspA]; exact hq.le) (boolLabel τ) (by rw [hmod']; exact hport)
      have hcls := support_compose_class hω hp hf hph hA (k := i'' * p + r) (k' := k)
        (by omega) hkspan.le (by rw [hmod', hmodk]) (boolLabel τ) (by rw [hmod']; exact hport)
      have hs0' : support (wordX (ω.compose R)) (wordY (ω.compose R)) (boolLabel τ)
          (i'' * p + r) = 0 := by rw [← hfix, hcls, hsup]
      have hpos : 1 ≤ i'' * p + r := by
        by_contra hno
        have h0 : i'' * p + r = 0 := by omega
        rw [h0] at hs0'
        cases τ <;> simp [boolLabel, support, wordX_zero, wordY_zero] at hs0'
      have hNm := Nat.mul_le_mul_right p hMN.le
      exact diagSignal_eq_zero hC' _ hpos (by omega) hs0'
    have hshift : k - i * p = (j - i) * p + r := by
      have : j * p = (j - i) * p + i * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [gain_diag, hshift]
    exact coeff_mul_gridExpand_eq_zero hp0 _ lc (j - i) r hr fun i' hi' => hzero i' (by omega)

end SkewRestorationClock.Strip
