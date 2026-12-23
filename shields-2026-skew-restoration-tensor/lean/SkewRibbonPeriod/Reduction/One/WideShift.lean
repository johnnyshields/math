-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/WideShift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/WideShift.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/WideShift.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CounterpartShiftTwo
import SkewRibbonPeriod.Reduction.RegroupLower

/-!
# The period-vector shift of a wide row composite

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "The row coding has only the initial `t` correction
and terminal `M a g + s = L g + t` correction.  Both are outside the internal marked bands."

For a legal nonempty mark `ω` of period `P` with phases `s`, `t` over a row of `m ≥ 2` cells, the
composite is the union of the copies `E + o + j v`, `j < m` (`mem_compose_row_any`, every attachment
case: the supplemental copies of the mixed cases never occur over a row).  `row_phase_shift`:
membership is invariant under `v` on the contents `[c₀ + u, c₀ + (m - 1) P + (s - t))` whenever
`t ≤ u`.  A cell of the lower copy at a diagonal below `s` is a middle-free diagonal of `E`, so its
translate by `v` is again in `E`; a cell of the upper copy at a diagonal at least `t` above the
period is in the upper copy, so its translate by `-v` is in `E`.

**Differs from the paper's route.**  `chart_shift_mem` stops `w` short of both ends of the middle
range; the extra length at both ends is what the two phase corrections cost.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **The composite of any mark over a row is the union of the copies `E + o + j v`.** -/
theorem mem_compose_row_any {ω : MarkedInner} {D : Diagram} {x₀ : ℤ × ℤ} {m : ℕ} (hm : 0 < m)
    (hV : ∀ x, x ∈ D ↔ ∃ jj : ℕ, jj < m ∧ x = x₀ + (0, (jj : ℤ))) :
    ∃ o : ℤ × ℤ, ∀ y, y ∈ ω.compose D ↔
      ∃ jj : ℕ, jj < m ∧ y - (o + (jj : ℤ) • ω.v) ∈ ω.E := by
  have hVne : D.Nonempty := ⟨x₀, (hV x₀).2 ⟨0, hm, by simp⟩⟩
  have hrow : ∀ x ∈ D, x.1 = x₀.1 := by
    intro x hx
    obtain ⟨jj, -, rfl⟩ := (hV x).1 hx
    simp
  have hlo : ∀ d ∈ D, diagLo D (content d) = d.1 := fun d hd =>
    diagLo_eq_of (by convert hd using 2; simp [content]) (fun i hi => by
      have := hrow _ hi; have := hrow _ hd; omega)
  have hhi : ∀ d ∈ D, diagHi D (content d) = d.1 := fun d hd =>
    diagHi_eq_of (by convert hd using 2; simp [content]) (fun i hi => by
      have := hrow _ hi; have := hrow _ hd; omega)
  have hnr : ∀ d ∈ D, ¬ ω.SameRibbon D d := by
    intro d hd h
    have h1 := hrow _ h.1
    have h2 := hrow _ hd
    simp at h1; omega
  have hcd : ∀ jj : ℕ, content (x₀ + (0, (jj : ℤ))) = content x₀ + (jj : ℤ) := by
    intro jj; simp [content]; ring
  have horig : ∀ jj : ℕ, jj < m →
      ω.origin D (x₀ + (0, (jj : ℤ))) = ω.origin D x₀ + (jj : ℤ) • ω.v := by
    intro jj hjj
    have hx₀ : x₀ ∈ D := (hV x₀).2 ⟨0, hm, by simp⟩
    have hd : x₀ + (0, (jj : ℤ)) ∈ D := (hV _).2 ⟨jj, hjj, rfl⟩
    unfold MarkedInner.origin
    rw [hlo _ hd, hhi _ hd, hlo _ hx₀, hhi _ hx₀, hcd]
    cases ω.case <;> simp only [add_smul] <;> simp <;> abel
  refine ⟨ω.origin D x₀, fun y => ?_⟩
  rw [mem_compose hVne]
  constructor
  · rintro (⟨d, hd, hx⟩ | ⟨d, hd, hr, -⟩)
    · obtain ⟨jj, hjj, rfl⟩ := (hV d).1 hd
      rw [mem_translate, horig jj hjj] at hx
      exact ⟨jj, hjj, hx⟩
    · exact absurd hr (hnr d hd)
  · rintro ⟨jj, hjj, hx⟩
    refine Or.inl ⟨x₀ + (0, (jj : ℤ)), (hV _).2 ⟨jj, hjj, rfl⟩, ?_⟩
    rw [mem_translate, horig jj hjj]
    exact hx

/-- A cell of `E` on a diagonal below the first phase lies in the lower copy. -/
theorem mem_W_of_lt_phase {ω : MarkedInner} (hl : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) {z : ℤ × ℤ} (hz : z ∈ ω.E) (hs : content z < minContent ω.E + s) :
    z ∈ ω.W := by
  by_contra hW
  obtain ⟨a, r, rfl⟩ := exists_cell ω z
  rw [content_cell] at hs
  have hq := hl.width_lt_period
  have hs2 := hph.2.1
  have ha0 := ((hl.mem_E).mp hz).1
  have hmid : ω.cell a r ∈ ω.middle :=
    hl.mem_middle.mpr ⟨hz, hW, hl.not_upper_of_lt (by omega)⟩
  have := content_mem_contents hmid
  rw [hl.contents_middle hph, Finset.mem_Icc, content_cell] at this
  omega

/-- A cell of `E` on a diagonal at least `t` above the period lies in the upper copy. -/
theorem sub_v_mem_W_of_ge_phase {ω : MarkedInner} (hl : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) {z : ℤ × ℤ} (hz : z ∈ ω.E)
    (hs : minContent ω.E + ω.period + t ≤ content z) : z - ω.v ∈ ω.W := by
  obtain ⟨a, r, rfl⟩ := exists_cell ω z
  rw [content_cell] at hs
  have hq := hl.width_lt_period
  have hs2 := hph.2.1
  have ht0 := hph.2.2.1
  have hW : ω.cell a r ∉ ω.W := by
    intro h
    have := (hl.mem_W).mp h
    omega
  by_contra hu
  have hmid : ω.cell a r ∈ ω.middle := by
    refine hl.mem_middle.mpr ⟨hz, hW, fun hup => hu ?_⟩
    have : ω.cell a r ∈ translate ω.v ω.W := hup
    rwa [mem_translate] at this
  have := content_mem_contents hmid
  rw [hl.contents_middle hph, Finset.mem_Icc, content_cell] at this
  omega

/-- **Membership in a wide row composite is `v`-invariant between the two phase corrections.** -/
theorem row_phase_shift {S : Diagram} {ω : MarkedInner} {D : Diagram} {P u m : ℕ} {t0 : ℤ × ℤ}
    {s t : ℤ} (hω : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hrow : IsRowDiagram D)
    (hspan : span D = m) (hm2 : 2 ≤ m) (hper : ω.period = (P : ℤ)) (hph : ω.IsPhases s t)
    (htu : t ≤ (u : ℤ)) (hS : S = translate t0 (ω.compose D)) :
    ∃ v : ℤ × ℤ, content v = (P : ℤ) ∧ ∀ y : ℤ × ℤ,
      minContent S + u ≤ content y →
      content y < minContent S + (((m - 1) * P : ℕ) : ℤ) + (s - t) → (y ∈ S ↔ y + v ∈ S) := by
  obtain ⟨x₀, hx₀⟩ := exists_translate_rowCells_of_isRow hD hrow
  have hcard : D.card = m := by
    have := hspan
    rw [hx₀, span_translate, span_rowCells] at this
    omega
  have hm : 0 < m := by omega
  have hV : ∀ x, x ∈ D ↔ ∃ jj : ℕ, jj < m ∧ x = x₀ + (0, (jj : ℤ)) := by
    intro x
    rw [hx₀, mem_translate, hcard]
    have e : x - x₀ = ((x - x₀).1, (x - x₀).2) := rfl
    rw [e, mem_rowCells]
    simp only [Prod.fst_sub, Prod.snd_sub]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(x.2 - x₀.2).toNat, by omega, by ext <;> simp <;> omega⟩
    · rintro ⟨jj, hjj, rfl⟩
      refine ⟨by simp, by simp, by simp; omega⟩
  obtain ⟨o, ho⟩ := mem_compose_row_any (ω := ω) hm hV
  have hω1 := hω.1
  have hp0 : 0 < ω.period := hω1.period_pos
  have hmem : ∀ y, y ∈ S ↔ ∃ jj : ℕ, jj < m ∧ y - t0 - (o + (jj : ℤ) • ω.v) ∈ ω.E := by
    intro y
    rw [hS, mem_translate, ho]
  have hcz : ∀ (y : ℤ × ℤ) (jj : ℤ), content (y - t0 - (o + jj • ω.v)) =
      content y - content t0 - content o - jj * ω.period := by
    intro y jj
    unfold MarkedInner.period content
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hEc := fun {z : ℤ × ℤ} (hz : z ∈ ω.E) => content_mem_E hω1 hz
  set K := content t0 + content o + minContent ω.E with hK
  have hEne : ω.E.Nonempty := hω.isConnectedSkew_E.2.1
  have hmin : minContent S = K := by
    obtain ⟨i, hi⟩ := mem_contents_iff.mp (minContent_mem hEne)
    set e : ℤ × ℤ := (i, i + minContent ω.E)
    have heS : e + t0 + o ∈ S := by
      rw [hmem]
      refine ⟨0, hm, ?_⟩
      simpa [add_sub_cancel_right, add_assoc, add_comm, add_left_comm] using hi
    apply minContent_eq_of
    · have := content_mem_contents heS
      rwa [content_add, content_add, show content e = minContent ω.E by simp [e, content],
        show minContent ω.E + content t0 + content o = K by rw [hK]; ring] at this
    · intro c hc
      obtain ⟨i', hi'⟩ := mem_contents_iff.mp hc
      obtain ⟨jj, -, hz⟩ := (hmem _).mp hi'
      have := (hEc hz).1
      rw [hcz] at this
      have : (0 : ℤ) ≤ (jj : ℤ) * ω.period := by positivity
      simp only [content] at *
      linarith
  have hup : ω.upper ⊆ ω.E := hω.nonemptyMark.2.2.2.1
  have hq := hω.width_lt_period
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  refine ⟨ω.v, by rw [← hper]; rfl, fun y h1 h2 => ?_⟩
  rw [hmin] at h1 h2
  have hLA : (((m - 1) * P : ℕ) : ℤ) = ((m : ℤ) - 1) * ω.period := by
    rw [hper]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  rw [hLA] at h2
  rw [hmem, hmem]
  constructor
  · rintro ⟨jj, hjj, hz⟩
    have hb := hEc hz
    rw [hcz] at hb
    by_cases hlt : jj + 1 < m
    · refine ⟨jj + 1, hlt, ?_⟩
      have e : y + ω.v - t0 - (o + ((jj + 1 : ℕ) : ℤ) • ω.v) =
          y - t0 - (o + (jj : ℤ) • ω.v) := by
        push_cast; rw [add_smul, one_smul]; abel
      rwa [e]
    · have hjm : jj + 1 = m := by omega
      refine ⟨jj, hjj, ?_⟩
      have hjz : (jj : ℤ) = (m : ℤ) - 1 := by omega
      have hlow : content (y - t0 - (o + (jj : ℤ) • ω.v)) < minContent ω.E + s := by
        rw [hcz, hjz]
        have : (m : ℤ) - 1 = ((m : ℤ) - 1) := rfl
        have hh : minContent ω.E = K - content t0 - content o := by rw [hK]; ring
        rw [hh]
        nlinarith
      have hW := mem_W_of_lt_phase hω hph hz hlow
      have hupz : y - t0 - (o + (jj : ℤ) • ω.v) + ω.v ∈ ω.upper := by
        change _ ∈ translate ω.v ω.W
        rw [mem_translate, add_sub_cancel_right]; exact hW
      have := hup hupz
      have e : y + ω.v - t0 - (o + (jj : ℤ) • ω.v) =
          y - t0 - (o + (jj : ℤ) • ω.v) + ω.v := by abel
      rwa [e]
  · rintro ⟨jj, hjj, hz⟩
    have hb := hEc hz
    have e1 : y + ω.v - t0 - (o + (jj : ℤ) • ω.v) =
        y - t0 - (o + ((jj : ℤ) - 1) • ω.v) := by
      rw [sub_smul, one_smul]; abel
    by_cases hj1 : 1 ≤ jj
    · refine ⟨jj - 1, by omega, ?_⟩
      have e2 : ((jj - 1 : ℕ) : ℤ) = (jj : ℤ) - 1 := by push_cast [hj1]; ring
      rw [e2]
      rwa [← e1]
    · have : jj = 0 := by omega
      subst this
      refine ⟨0, hm, ?_⟩
      have hge : minContent ω.E + ω.period + t ≤ content (y + ω.v - t0 - (o + ((0 : ℕ) : ℤ) • ω.v)) := by
        rw [show y + ω.v - t0 - (o + ((0 : ℕ) : ℤ) • ω.v) = y - t0 - (o + ((0 : ℕ) : ℤ) • ω.v) + ω.v
          by abel, content_add, hcz]
        have hh : minContent ω.E = K - content t0 - content o := by rw [hK]; ring
        have hvp : content ω.v = ω.period := rfl
        rw [hvp, hh]
        push_cast
        linarith
      have := sub_v_mem_W_of_ge_phase hω hph hz hge
      have hWE : y + ω.v - t0 - (o + ((0 : ℕ) : ℤ) • ω.v) - ω.v ∈ ω.W := this
      have hWsub : ω.W ⊆ ω.E := hω.nonemptyMark.2.2.1
      have := hWsub hWE
      rwa [show y + ω.v - t0 - (o + ((0 : ℕ) : ℤ) • ω.v) - ω.v =
        y - t0 - (o + ((0 : ℕ) : ℤ) • ω.v) by
          simp only [Nat.cast_zero, zero_smul, add_zero]; abel] at this

end SkewRibbonPeriod
