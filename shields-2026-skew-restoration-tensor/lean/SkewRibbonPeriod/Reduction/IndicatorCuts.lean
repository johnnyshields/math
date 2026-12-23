-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/IndicatorCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/IndicatorCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/IndicatorCuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoprimeCuts
import SkewRibbonPeriod.Reduction.BandClassParts
import SkewRibbonPeriod.Reduction.PortLocalize
import SkewRibbonPeriod.Reduction.RegroupLower

/-!
# The whole indicator from the class specialization of the seam identity

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`, `lem:mark-pair`): "Exactly the cut sets contained
in the class-`f` positions survive.  The result is the entire canonical polynomial of their actual
indicator ribbon ... On the wide row side its indicator word has period `a` ... The indicator class
has strict area `L < n`, and its two actual periods `a, b` are coprime ... Choose any class that
occurs.  Its indicator has a cut, so it is the whole column."

* `chart_shift_mem`, `source_shift_mem`: a row-outer composite, and so the coincident source, is invariant under the period vector `v`, of content
  `A g`, on the contents `[c₀ + u, c₀ + (L - A) g)`; read off `mem_compose_row`.
* `component_shift`: a component of a diagram confined to a content window `[a, b]` translates by
  `v` to a component, when membership is `v`-invariant on `[a - 1, b + 1]`.
* `classCuts_periodic`: the positions of the internal bands of the source carrying a given class
  form an `A`-periodic cut set on `(0, L)`.
* `IndicatorSeamEquality`, the analytic input: the indicator seam polynomial of the class-`φ`
  positions of the source equals that of a `B`-periodic cut set.  This is the output of
  `seam_indicator_eq` at the actual ports of the two parents.
* `indicatorWhole_of_seam`: `IndicatorWhole` from `IndicatorSeamEquality`, by
  `ribQ_coprime_periodic`.
* `IndicatorSeamEquality` splits into two named halves on the counterpart `T` of period `B g`
  (`CounterpartOf`): `ClassSeamEquality`, the analytic half, that the class-`φ` positions of `S`
  and `T` carry ribbons with one canonical polynomial; and `CounterpartClassPeriodic`, the
  geometric half, that the class positions of `T` are `B`-periodic.  `indicatorSeamEquality_of`
  assembles the equality from them.  The class specialization step of the analytic half, at the
  actual band functions, is `class_seam_localize` (`PortClass.lean`).

Differs from the paper's route.  The paper makes both indicator natives lines through coprime
charts and the line alternative; here the coprime-period rigidity of `ribQ_coprime_periodic` reads
the degree-two component directly, so the ribbon classification is not used at this step.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

attribute [local instance 10] Classical.propDecidable

/-! ### Translating a confined component -/

theorem content_of_cellAdj {a b : ℤ × ℤ} (h : CellAdj a b) :
    content b = content a + 1 ∨ content b = content a - 1 := by
  rw [cellAdj_iff] at h
  unfold content
  omega

section Shift

variable {X : Diagram} {v : ℤ × ℤ} {lo hi : ℤ}

/-- A cell reached from `x + v` pulls back into the component of `x`. -/
theorem reach_pullback
    (h : ∀ y, lo - 1 ≤ content y → content y ≤ hi + 1 → (y ∈ X ↔ y + v ∈ X))
    {x : ℤ × ℤ} (hw : ∀ y ∈ X.filter (DiagReach X x), lo ≤ content y ∧ content y ≤ hi)
    (hx : x ∈ X) {z : ℤ × ℤ} (hz : DiagReach X (x + v) z) :
    z - v ∈ X.filter (DiagReach X x) := by
  induction hz with
  | refl => simpa using mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨-, hcX, hadj⟩ := hbc
    obtain ⟨hbX, hbr⟩ := mem_filter.mp ih
    obtain ⟨h1, h2⟩ := hw _ ih
    have hadj' : CellAdj (b - v) (c - v) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, cellAdj_add_iff]; exact hadj
    have hcc := content_of_cellAdj hadj'
    have hcv : c - v ∈ X := by
      rw [h (c - v) (by omega) (by omega), sub_add_cancel]; exact hcX
    exact mem_filter.mpr ⟨hcv, Relation.ReflTransGen.tail hbr ⟨hbX, hcv, hadj'⟩⟩

/-- **A confined component translates to a component.** -/
theorem component_shift
    (h : ∀ y, lo - 1 ≤ content y → content y ≤ hi + 1 → (y ∈ X ↔ y + v ∈ X))
    {C : Diagram} (hC : C ∈ edgeComponents X) (hw : ∀ y ∈ C, lo ≤ content y ∧ content y ≤ hi) :
    translate v C ∈ edgeComponents X := by
  obtain ⟨x, hx, rfl⟩ := mem_edgeComponents.mp hC
  have hxw := hw x (mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩)
  have hxv : x + v ∈ X := (h x (by omega) (by omega)).mp hx
  refine mem_edgeComponents.mpr ⟨x + v, hxv, ?_⟩
  ext z
  rw [mem_translate]
  constructor
  · intro hz
    have hzw := hw _ hz
    obtain ⟨hzX, hzr⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨by simpa using (h (z - v) (by omega) (by omega)).mp hzX, ?_⟩
    -- map the path from `x` to `z - v` by `+ v`
    have key : ∀ w, DiagReach X x w → DiagReach X (x + v) (w + v) := by
      intro w hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c hxb hbc ih =>
        obtain ⟨hbX, hcX, hadj⟩ := hbc
        have hb := hw b (mem_filter.mpr ⟨hbX, hxb⟩)
        have hc := hw c (mem_filter.mpr ⟨hcX, Relation.ReflTransGen.tail hxb ⟨hbX, hcX, hadj⟩⟩)
        refine Relation.ReflTransGen.tail ih ⟨(h b (by omega) (by omega)).mp hbX,
          (h c (by omega) (by omega)).mp hcX, ?_⟩
        rw [cellAdj_add_iff]; exact hadj
    simpa using key _ hzr
  · intro hz
    exact reach_pullback h hw hx (mem_filter.mp hz).2

end Shift

/-! ### The source is periodic in its middle -/

/-- **A row-outer composite is invariant under its period vector in the middle**: for an ordinary
legal chart with a row outer of `m` cells, period `P` and width `W`, membership in a translate `S`
of the parent is invariant under the period vector on the contents
`[c₀ + W, c₀ + (m - 1) P)`. -/
theorem chart_shift_mem {S : Diagram} {χS : Chart} {P u m : ℕ} (hD : IsConnectedSkew χS.D)
    (hE2 : 2 ≤ χS.ω.E.card) (hω : χS.ω.IsLegal) (hord : ¬ χS.ω.case.IsMixed)
    (hrow : IsRowDiagram χS.D) {t : ℤ × ℤ} (hSt : S = translate t χS.parent)
    (hspan : span χS.D = m) (hm2 : 1 ≤ m) (hper : χS.ω.period = (P : ℤ))
    (hwid : χS.ω.width = u) :
    ∃ v : ℤ × ℤ, content v = (P : ℤ) ∧ ∀ y : ℤ × ℤ,
      minContent S + u ≤ content y → content y < minContent S + (((m - 1) * P : ℕ) : ℤ) →
        (y ∈ S ↔ y + v ∈ S) := by
  set ω := χS.ω
  obtain ⟨x₀, hx₀⟩ := exists_translate_rowCells_of_isRow hD hrow
  have hcard : χS.D.card = m := by
    have := hspan
    rw [hx₀, span_translate, span_rowCells] at this
    omega
  have hm : 0 < m := by omega
  have hV : ∀ x, x ∈ χS.D ↔ ∃ jj : ℕ, jj < m ∧ x = x₀ + (0, (jj : ℤ)) := by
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
  have hp : ω.period = (P : ℤ) := hper
  have hw : (ω.width : ℤ) = u := by rw [show ω.width = u from hwid]
  have hp0 : 0 < ω.period := hω.period_pos
  have hmem : ∀ y, y ∈ S ↔ ∃ jj : ℕ, jj < m ∧ y - t - (ω.lat x₀ + (jj : ℤ) • ω.v) ∈ ω.E := by
    intro y
    rw [hSt, mem_translate]
    exact mem_compose_row hord hm hV
  have hcz : ∀ (y : ℤ × ℤ) (jj : ℤ), content (y - t - (ω.lat x₀ + jj • ω.v)) =
      content y - content t - content (ω.lat x₀) - jj * ω.period := by
    intro y jj
    unfold MarkedInner.period content
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hEc := fun {z : ℤ × ℤ} (hz : z ∈ ω.E) => content_mem_E hω hz
  set K := content t + content (ω.lat x₀) + minContent ω.E with hK
  -- the least content of the source
  have hEne : ω.E.Nonempty := Finset.card_pos.mp (by omega)
  have hmin : minContent S = K := by
    obtain ⟨i, hi⟩ := mem_contents_iff.mp (minContent_mem hEne)
    set e : ℤ × ℤ := (i, i + minContent ω.E)
    have heS : e + t + ω.lat x₀ ∈ S := by
      rw [hmem]
      refine ⟨0, hm, ?_⟩
      simpa [add_sub_cancel_right, add_assoc, add_comm, add_left_comm] using hi
    apply minContent_eq_of
    · have := content_mem_contents heS
      rwa [content_add, content_add, show content e = minContent ω.E by simp [e, content],
        show minContent ω.E + content t + content (ω.lat x₀) = K by rw [hK]; ring] at this
    · intro c hc
      obtain ⟨i', hi'⟩ := mem_contents_iff.mp hc
      obtain ⟨jj, -, hz⟩ := (hmem _).mp hi'
      have := (hEc hz).1
      rw [hcz] at this
      have : (0 : ℤ) ≤ (jj : ℤ) * ω.period := by positivity
      simp only [content] at *
      linarith
  refine ⟨ω.v, ?_, fun y h1 h2 => ?_⟩
  · rw [← hp]; rfl
  rw [hmin] at h1 h2
  have hLA : (((m - 1) * P : ℕ) : ℤ) = ((m : ℤ) - 1) * ω.period := by
    rw [hp]; push_cast [Nat.cast_sub hm2]; ring
  rw [hLA] at h2
  rw [hmem, hmem]
  constructor
  · rintro ⟨jj, hjj, hz⟩
    have hb := hEc hz
    rw [hcz] at hb
    have hlt : jj + 1 < m := by
      by_contra hc
      have : ((m : ℤ) - 1) * ω.period ≤ (jj : ℤ) * ω.period :=
        mul_le_mul_of_nonneg_right (by push_cast; omega) hp0.le
      linarith [hb.1]
    refine ⟨jj + 1, hlt, ?_⟩
    have e : y + ω.v - t - (ω.lat x₀ + ((jj + 1 : ℕ) : ℤ) • ω.v) =
        y - t - (ω.lat x₀ + (jj : ℤ) • ω.v) := by
      push_cast; rw [add_smul, one_smul]; abel
    rwa [e]
  · rintro ⟨jj, hjj, hz⟩
    have hb := hEc hz
    have e1 : y + ω.v - t - (ω.lat x₀ + (jj : ℤ) • ω.v) =
        y - t - (ω.lat x₀ + ((jj : ℤ) - 1) • ω.v) := by
      rw [sub_smul, one_smul]; abel
    rw [e1, hcz] at hb
    have hj1 : 1 ≤ jj := by
      by_contra hc
      have : jj = 0 := by omega
      subst this
      simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul, sub_neg_eq_add] at hb
      have := hb.2
      rw [hw] at this
      linarith
    refine ⟨jj - 1, by omega, ?_⟩
    have e2 : ((jj - 1 : ℕ) : ℤ) = (jj : ℤ) - 1 := by push_cast [hj1]; ring
    rwa [e2, ← e1]


/-- **The coincident source is invariant under its period vector in the middle.** -/
theorem source_shift_mem {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) :
    ∃ v : ℤ × ℤ, content v = ((A * g : ℕ) : ℤ) ∧ ∀ y : ℤ × ℤ,
      minContent S + u ≤ content y → content y < minContent S + (((L - A) * g : ℕ) : ℤ) →
        (y ∈ S ↔ y + v ∈ S) := by
  obtain ⟨⟨hD, -, hE2, hω⟩, ⟨t, hSt⟩, -⟩ := hfr.minimal
  have hord : ¬ χS.ω.case.IsMixed := by rw [hfr.case_a]; simp [AttachCase.IsMixed]
  have e : (L - A) * g = (m - 1) * (A * g) := by
    rw [hfr.L_eq, Nat.sub_mul, Nat.sub_mul, one_mul]; ring_nf
  rw [e]
  exact chart_shift_mem hD hE2 hω hord hfr.outer_row hSt hfr.outer_span
    (by have := hfr.outer_two; omega) hfr.period hfr.width

/-! ### The class positions are `A`-periodic -/

/-- The internal bands of `S` carrying a component of class `φ`. -/
noncomputable def classCuts (S : Diagram) (g u L : ℕ) (φ : Lambda) : Finset ℕ :=
  (Ioo 0 L).filter fun i => ∃ C ∈ bandComponents S g u i, cellSchur C = φ

theorem interior_shift {S : Diagram} {v : ℤ × ℤ} {lo hi : ℤ}
    (h : ∀ y, lo ≤ content y → content y ≤ hi → (y ∈ S ↔ y + v ∈ S)) :
    ∀ y, lo ≤ content y → content y ≤ hi → (y ∈ interior S ↔ y + v ∈ interior S) := by
  intro y h1 h2
  have hce : content (y + eCell) = content y := by
    rw [content_add]; simp [eCell, content]
  unfold interior
  rw [mem_filter, mem_filter, h y h1 h2, h (y + eCell) (by omega) (by omega),
    show y + eCell + v = y + v + eCell by abel]

/-- A band component translates by the period vector to a band component `A` bands later. -/
theorem bandComponent_shift {S : Diagram} {g u L : ℕ} {v : ℤ × ℤ} {A : ℕ}
    (hv : content v = ((A * g : ℕ) : ℤ)) (hug : u < g)
    (h : ∀ y, minContent S + u ≤ content y → content y < minContent S + (((L - A) * g : ℕ) : ℤ) →
      (y ∈ S ↔ y + v ∈ S))
    {i : ℕ} (hi : 0 < i) (hiA : i + A < L) {C : Diagram} (hC : C ∈ bandComponents S g u i) :
    translate v C ∈ bandComponents S g u (i + A) := by
  obtain ⟨hCm, hCne, hCw⟩ := mem_filter.mp hC
  have hig : u + 1 ≤ i * g := by nlinarith
  have hiu : i * g + u < (L - A) * g := by
    have : (i + 1) * g ≤ (L - A) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hI := interior_shift (S := S) (v := v) (lo := minContent S + ((i * g : ℕ) : ℤ) - 1)
    (hi := minContent S + ((i * g : ℕ) : ℤ) + u) (fun y h1 h2 => h y (by push_cast at *; omega)
      (by push_cast at *; omega))
  have hT := component_shift (X := interior S) (v := v)
    (lo := minContent S + ((i * g : ℕ) : ℤ)) (hi := minContent S + ((i * g : ℕ) : ℤ) + u - 1)
    (fun y h1 h2 => hI y (by omega) (by omega)) hCm (fun y hy => hCw y hy)
  refine mem_filter.mpr ⟨hT, ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := hCne; exact ⟨x + v, by rw [mem_translate]; simpa using hx⟩
  · rw [mem_translate] at hx
    have := hCw _ hx
    rw [content_sub, hv] at this
    push_cast at this ⊢
    constructor <;> nlinarith [this.1, this.2]

/-- A band component translates back by the period vector. -/
theorem bandComponent_unshift {S : Diagram} {g u L : ℕ} {v : ℤ × ℤ} {A : ℕ}
    (hv : content v = ((A * g : ℕ) : ℤ)) (hug : u < g)
    (h : ∀ y, minContent S + u ≤ content y → content y < minContent S + (((L - A) * g : ℕ) : ℤ) →
      (y ∈ S ↔ y + v ∈ S))
    {i : ℕ} (hi : 0 < i) (hiA : i + A < L) {C : Diagram}
    (hC : C ∈ bandComponents S g u (i + A)) :
    translate (-v) C ∈ bandComponents S g u i := by
  obtain ⟨hCm, hCne, hCw⟩ := mem_filter.mp hC
  have hig : u + 1 ≤ i * g := by nlinarith
  have hiu : i * g + u < (L - A) * g := by
    have : (i + 1) * g ≤ (L - A) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hcv : ∀ y : ℤ × ℤ, content (y + -v) = content y - ((A * g : ℕ) : ℤ) := by
    intro y; rw [content_add, content_neg_cell, hv]; ring
  have hI := interior_shift (S := S) (v := -v)
    (lo := minContent S + ((i * g : ℕ) : ℤ) + ((A * g : ℕ) : ℤ) - 1)
    (hi := minContent S + ((i * g : ℕ) : ℤ) + ((A * g : ℕ) : ℤ) + u) (fun y h1 h2 => by
      have := h (y + -v) (by rw [hcv]; push_cast at *; omega) (by rw [hcv]; push_cast at *; omega)
      rw [neg_add_cancel_right] at this
      exact this.symm)
  have hT := component_shift (X := interior S) (v := -v)
    (lo := minContent S + ((i * g : ℕ) : ℤ) + ((A * g : ℕ) : ℤ))
    (hi := minContent S + ((i * g : ℕ) : ℤ) + ((A * g : ℕ) : ℤ) + u - 1)
    (fun y h1 h2 => hI y (by omega) (by omega)) hCm (fun y hy => by
      have := hCw y hy; push_cast at this ⊢; constructor <;> nlinarith [this.1, this.2])
  refine mem_filter.mpr ⟨hT, ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := hCne; exact ⟨x + -v, by rw [mem_translate]; simpa using hx⟩
  · rw [mem_translate, sub_neg_eq_add] at hx
    have := hCw _ hx
    rw [content_add, hv] at this
    push_cast at this ⊢
    constructor <;> nlinarith [this.1, this.2]

/-- **The class positions of the coincident source are `A`-periodic.** -/
theorem classCuts_periodic {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) (φ : Lambda) :
    PeriodicCuts A L (classCuts S g u L φ) := by
  obtain ⟨v, hv, h⟩ := source_shift_mem hfr
  have hug := hfr.width_lt
  intro i hi hiA
  unfold classCuts
  simp only [mem_filter, mem_Ioo]
  constructor
  · rintro ⟨-, C, hC, hφ⟩
    exact ⟨⟨by omega, hiA⟩, translate v C, bandComponent_shift hv hug h hi hiA hC,
      by rw [cellSchur_translate]; exact hφ⟩
  · rintro ⟨-, C, hC, hφ⟩
    exact ⟨⟨hi, by omega⟩, translate (-v) C, bandComponent_unshift hv hug h hi hiA hC,
      by rw [cellSchur_translate]; exact hφ⟩


/-! ### The whole indicator -/

/-- **The indicator seam equality** (`lem:one-coincident-entry`, "Exactly the cut sets contained in
the class-`f` positions survive.  The result is the entire canonical polynomial of their actual
indicator ribbon.  Equal canonical functions have the same positive Schur associate.  On the wide
row side its indicator word has period `a`"): the ribbon of the class-`φ` positions of the
coincident source has the canonical polynomial of a ribbon whose cut set has the other period `B`.
This is `seam_indicator_eq` at the actual ports `∂_{h_u} s_{B_i} / s_{B_i}` of the two parents,
with the counterpart's class positions read through its period-`B g` chart. -/
def IndicatorSeamEquality : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ φ : Lambda,
      ∃ C' : Finset ℕ, PeriodicCuts B L C' ∧ ribQ (classCuts S g u L φ) L = ribQ C' L

/-- `A + B ≤ L` in either regime of the frame. -/
theorem ReaderFrame.add_le {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) : A + B ≤ L := by
  have hA := hfr.A_two
  have hB := hfr.B_two
  have hm := hfr.outer_two
  have hL := hfr.L_eq
  rcases hfr.regime with ⟨h1, -⟩ | ⟨-, hj, hk, h2⟩
  · rw [h1]; nlinarith
  · have : 2 * A ≤ L := by rw [hL]; nlinarith
    have : 2 * B + 1 ≤ L := by rw [h2]; nlinarith
    omega

/-- **`IndicatorWhole` from the indicator seam equality**, by the coprime-period rigidity of the
degree-two component (`ribQ_coprime_periodic`). -/
theorem indicatorWhole_of_seam (hE : IndicatorSeamEquality) : IndicatorWhole := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS φ ⟨i₀, hi₀, hi₀L, hocc⟩ i hi hiL
  have hfr := hS.frame
  obtain ⟨C', hC', heq⟩ := hE c S χS A B g u m j k L r hnd hcase hS φ
  have hAL : A ∣ L := ⟨m, by rw [hfr.L_eq, mul_comm]⟩
  rcases ribQ_coprime_periodic hfr.A_two hfr.B_two hfr.coprime hAL hfr.add_le
      (classCuts_periodic hfr φ) hC' heq with h0 | h1
  · exact absurd (mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, hi₀L⟩, hocc⟩) (h0 i₀ (by omega) hi₀L)
  · exact (mem_filter.mp (h1 i (by omega) hiL)).2


/-! ### The seam equality, split into its analytic and its geometric half -/

/-- `T` is the other parent of the comparison, of period `B g`, transported as `S` is. -/
def CounterpartOf {n : ℕ} {F H : Diagram} {χ χ' : Chart} (_c : Comparison n F H χ χ')
    (S T : Diagram) (B g : ℕ) : Prop :=
  ∃ t t' : ℤ × ℤ,
    (χ'.period = ((B * g : ℕ) : ℤ) ∧ ((S = translate t F ∧ T = translate t' H) ∨
      (S = translate t (antitranspose F) ∧ T = translate t' (antitranspose H)))) ∨
    (χ.period = ((B * g : ℕ) : ℤ) ∧ ((S = translate t H ∧ T = translate t' F) ∨
      (S = translate t (antitranspose H) ∧ T = translate t' (antitranspose F))))

theorem exists_counterpartOf {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hS : CoincidentSource c S χS A B g u m j k L r) : ∃ T, CounterpartOf c S T B g := by
  rcases hS.side with ⟨-, ⟨t, h | h⟩, -, hq, -⟩ | ⟨-, ⟨t, h | h⟩, -, hp, -⟩
  · exact ⟨H, t, 0, Or.inl ⟨hq, Or.inl ⟨h, (SkewGluing.translate_zero).symm⟩⟩⟩
  · exact ⟨translate 0 (antitranspose H), t, 0, Or.inl ⟨hq, Or.inr ⟨h, rfl⟩⟩⟩
  · exact ⟨F, t, 0, Or.inr ⟨hp, Or.inl ⟨h, (SkewGluing.translate_zero).symm⟩⟩⟩
  · exact ⟨translate 0 (antitranspose F), t, 0, Or.inr ⟨hp, Or.inr ⟨h, rfl⟩⟩⟩

/-- **The class seam equality**, the analytic half (`eq:weighted-seam-ribbon`,
`lem:one-coincident-entry`, "Exactly the cut sets contained in the class-`f` positions survive.
The result is the entire canonical polynomial of their actual indicator ribbon.  Equal canonical
functions have the same positive Schur associate"): the class-`φ` positions of the source and of
its counterpart carry ribbons with one canonical polynomial.  This is `seam_indicator_eq` at the
actual ports `∂_{h_u} s_{B_i} / s_{B_i}` of the two parents. -/
def ClassSeamEquality : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g → ∀ φ : Lambda,
      ribQ (classCuts S g u L φ) L = ribQ (classCuts T g u L φ) L

/-- **The counterpart class positions are `B`-periodic**, the geometric half
(`lem:one-coincident-entry`, "The row coding has only the initial `t` correction and terminal
`M a g + s = L g + t` correction.  Both are outside the internal marked bands, so their complete
component words have period `a`"; `lem:mark-pair`, "The original seam assignment gives literal
charts through `A_0`- and `B_0`-cell ribbon natives"). -/
def CounterpartClassPeriodic : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g → ∀ φ : Lambda,
      PeriodicCuts B L (classCuts T g u L φ)

/-- `IndicatorSeamEquality` from its analytic and its geometric half. -/
theorem indicatorSeamEquality_of (hA : ClassSeamEquality) (hG : CounterpartClassPeriodic) :
    IndicatorSeamEquality := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS φ
  obtain ⟨T, hT⟩ := exists_counterpartOf c hS
  exact ⟨classCuts T g u L φ, hG c S χS A B g u m j k L r hnd hcase hS T hT φ,
    hA c S χS A B g u m j k L r hnd hcase hS T hT φ⟩

/-- `IndicatorWhole` from the class seam equality and the counterpart periodicity. -/
theorem indicatorWhole_of_halves (hA : ClassSeamEquality) (hG : CounterpartClassPeriodic) :
    IndicatorWhole :=
  indicatorWhole_of_seam (indicatorSeamEquality_of hA hG)

end SkewRibbonPeriod
