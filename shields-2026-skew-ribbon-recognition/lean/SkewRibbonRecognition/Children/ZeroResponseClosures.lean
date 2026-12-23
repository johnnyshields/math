/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinaryOppositeShape
import SkewRibbonRecognition.Completion.RecognitionCur

/-! # The native signatures read from an actual zero response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix` and `ph:ordinary-zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

private theorem landingShapes_of_current : LandingShapesCur :=
  landingShapesCur_of_I landingBranchIInput_of_opposite_columns

/-- At an ordinary zero matrix the two complete native shift closures hold, with the genuine
returned row and column exempted (`ph:ordinary-zero`). -/
theorem ordinary_zero_closures_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a) {s t : ℤ} (hph : L.μ.IsPhases s t)
    (hz : ¬ landingAct L) :
    ShiftClosedOn (nativeRowSet L.μ.E L.μ.period.toNat s.toNat) L.μ.period.toNat L.δ
        (fun x => x ≠ s.toNat) ∧
      ShiftClosedOn (nativeColSet L.μ.E L.μ.period.toNat) L.μ.period.toNat (-L.δ)
        (fun x => x ≠ t.toNat) := by
  obtain ⟨hR, hC⟩ := ordinaryZeroReadersCoreLtCur_of landingShapes_of_current
    n F H χ ψ L s t hb hcur hW hc hph hz
  have hM : 2 ≤ span L.V := by have := L.span_ge; omega
  exact ordinary_closures_of_zero_matrix_lt L.legal hW hc hph L.connV hM L.w_lt L.w_ne
    (mates_of_ctx hb) hR hC

/-- At an empty finer the two complete native word incidences use the actual upper width
(`ph:ordinary-zero`), not an existential shift. -/
theorem empty_zero_closures_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hW : L.μ.W = ∅) (hz : ¬ landingAct L) :
    EmptyCycles.EmptyCyclesData L.μ.E L.μ.period.toNat L.w := by
  obtain ⟨hR, hC⟩ := emptyZeroReadersCoreCur_of landingShapes_of_current n F H χ ψ L hb hcur hW hz
  have hw0 : 0 < L.w := by
    have hv0 : L.μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    have hwne := L.w_ne
    omega
  exact empty_cycles_of_readers L.legal hW L.connV hw0 L.w_lt (mates_of_ctx hb) hR hC

private theorem mixed_port_count {A B : ℤ → ℤ} {r v s t g : ℕ} (h : MixCtx A B r v s t g) :
    ∑ j ∈ Finset.range (r / g),
      (mnA A (j * g + t % g) + mnA A (j * g + s % g)) = (r / g + 1 : ℕ) := by
  have ht := Nat.mod_lt t h.g_pos
  have hs := Nat.mod_lt s h.g_pos
  have e := h.blocks_sum (-1) (fun j => mnA A (j * g + t % g) + mnA A (j * g + s % g))
    (fun j hj => by
      have hj' : j * g + g ≤ r := by simpa [add_mul] using hj
      rw [h.win.2 (j * g) (j * g + t % g) (j * g + s % g) (by omega)
        (by omega) (by omega) (mod_blk ht) (by omega) (by omega) (mod_blk hs)]
      ring)
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

/-- The actual mixed zero matrix supplies the two complete residue-class conditions, distinct
ports, and the total port occupancy `r/g` after removal of `t`.  The `mnA` word in the
identity counts that original contact as well, so its sum is one larger. -/
theorem mixed_zero_signature_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hw : 0 < L.w) (hz : ¬ landingAct L) :
    let r := L.μ.period.toNat
    let g := Int.gcd (r : ℤ) L.δ
    ∃ s t : ℤ, L.μ.IsPhases s t ∧
      0 < L.μ.width % g ∧ L.μ.width % g < g ∧
      FullOrEmptyAll (mixRowSet L.μ.E r) g r ∧
      FullOrEmptyOff2 (mixColSet L.μ.E r t.toNat) g r t.toNat s.toNat ∧
      t.toNat % g ≠ s.toNat % g ∧
      ∑ j ∈ Finset.range (r / g),
        (mnA (wordA L.μ.E) (j * g + t.toNat % g) +
          mnA (wordA L.μ.E) (j * g + s.toNat % g)) = (r / g + 1 : ℕ) := by
  intro r g
  have hcore := mixedZeroReadersCoreCur_of landingShapes_of_current
  rcases mixedZeroResponseCur_of_core hcore n F H χ ψ L hb hcur hc hw with ha | h
  · exact (hz ha).elim
  obtain ⟨s, t, hph, hδ, hv, hrows, hcols⟩ := h
  have hr : 0 < r := by have := L.legal.period_pos; dsimp [r]; omega
  have hR (x : ℕ) (hx : x ∈ mixRowSet L.μ.E r) : x < r :=
    Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hC (x : ℕ) (hx : x ∈ mixColSet L.μ.E r t.toNat) : x < r := by
    have hx' := (Finset.mem_erase.mp hx).2
    unfold nativeColSet at hx'
    rcases Finset.mem_insert.mp hx' with rfl | hx'
    · exact hr
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hx').1
  have h0 : 0 ∉ mixRowSet L.μ.E r := by simp [mixRowSet]
  obtain ⟨hg2, hglt, -⟩ := gcd_facts hR hr (g := g) rfl hrows h0 hv hδ
  have hgr : g ∣ r := by exact_mod_cast Int.gcd_dvd_left (r : ℤ) L.δ
  have hB := fullOrEmptyAll_of_shiftClosed hR hr (g := g) rfl hrows
  have hC' := fullOrEmptyOff2_of_shiftClosed (e₁ := t.toNat) (e₂ := s.toNat) hC hr
    (show g = Int.gcd (r : ℤ) (-L.δ) by dsimp only [g]; rw [Int.gcd_neg]) hcols
  have hW := nonempty_of_mixed L.legal (Or.inr hc)
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have ctx := SkewGluing.FoldSupplied.IsLegalNonempty.mixCtx hl hc hph hg2 hgr hglt hB hC'
  exact ⟨s, t, hph, ctx.a_pos, Nat.mod_lt _ (by omega), hB, hC', ctx.win.1, mixed_port_count ctx⟩

end SkewRibbonRecognition
