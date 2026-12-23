-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CounterpartShiftTwo.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CounterpartShiftTwo.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CounterpartShiftTwo.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CounterpartBand
import SkewRibbonPeriod.Empty.CoincidentFrameLine

/-!
# The two-coincident counterpart is invariant under its period vector

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, after `lem:mark-pair`): "it supplies actual same-selector line outers of `B_0,
A_0` cells, respectively.  Full transports put both in the ordinary-(a) row frame, where all
internal marked components have the single class `B`."

* `ShiftOn X P lo hi`: membership in `X` is invariant under a vector of content `P` on the
  contents `[c₀ + lo, c₀ + hi)`, `c₀` the least content of `X`.  It passes to translates and
  antitransposes (contents and heights are kept), hence along `IsTransportOf`.
* `counterpart_shift_two`: in the two-coincident regime, once the counterpart outer is a line
  (`CounterpartRibbonLineTwo`), the counterpart has `ShiftOn T (B g) u ((L - B) g)`.  The
  coincident chart of the counterpart is carried to the row frame (`coin_row_frame`), where
  `chart_shift_mem` applies; its width is `u` (`counterpart_heights_coin`) and its outer has
  `L / B` cells.
* `CounterpartShiftOne`, the one-coincident regime, is a named input; `counterpartShift_of`
  assembles `CounterpartShift`, and `indicatorSeamEquality_of_parts` the indicator seam equality.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- Membership in `X` is invariant under a vector of content `P` on `[c₀ + lo, c₀ + hi)`. -/
def ShiftOn (X : Diagram) (P lo hi : ℕ) : Prop :=
  ∃ v : ℤ × ℤ, content v = (P : ℤ) ∧ ∀ y : ℤ × ℤ, minContent X + lo ≤ content y →
    content y < minContent X + hi → (y ∈ X ↔ y + v ∈ X)

theorem ShiftOn.translate {X : Diagram} (hX : X.Nonempty) {P lo hi : ℕ} (h : ShiftOn X P lo hi)
    (t : ℤ × ℤ) : ShiftOn (SkewGluing.translate t X) P lo hi := by
  obtain ⟨v, hv, hm⟩ := h
  refine ⟨v, hv, fun y h1 h2 => ?_⟩
  rw [minContent_translate hX] at h1 h2
  have hc : content (y - t) = content y - content t := by
    unfold content; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [mem_translate, mem_translate, show y + v - t = (y - t) + v by abel]
  exact hm (y - t) (by rw [hc]; omega) (by rw [hc]; omega)

theorem ShiftOn.antitranspose {X : Diagram} {P lo hi : ℕ} (h : ShiftOn X P lo hi) :
    ShiftOn (SkewGluing.antitranspose X) P lo hi := by
  obtain ⟨v, hv, hm⟩ := h
  refine ⟨(-v.2, -v.1), by rw [content_antitranspose]; exact hv, fun y h1 h2 => ?_⟩
  rw [minContent_antitranspose] at h1 h2
  rw [mem_antitranspose, mem_antitranspose]
  have e : (-(y + (-v.2, -v.1)).2, -(y + (-v.2, -v.1)).1) = (-y.2, -y.1) + v := by
    ext <;> simp <;> ring
  rw [e]
  exact hm _ (by rw [content_antitranspose]; exact h1) (by rw [content_antitranspose]; exact h2)

theorem ShiftOn.of_transport {X T : Diagram} (hX : X.Nonempty) {P lo hi : ℕ}
    (h : ShiftOn X P lo hi) (hT : IsTransportOf T X) : ShiftOn T P lo hi := by
  obtain ⟨t, rfl | rfl⟩ := hT
  · exact h.translate hX t
  · exact h.antitranspose.translate (antitranspose_nonempty_iff.mpr hX) t

/-- `IsTransportOf` composes through `X`. -/
theorem isTransportOf_trans {T X Y : Diagram} (h1 : IsTransportOf T X) (h2 : IsTransportOf X Y) :
    IsTransportOf T Y := by
  obtain ⟨t, rfl | rfl⟩ := h1 <;> obtain ⟨s, rfl | rfl⟩ := h2
  · exact ⟨t + s, Or.inl (by rw [SkewGluing.translate_translate])⟩
  · exact ⟨t + s, Or.inr (by rw [SkewGluing.translate_translate])⟩
  · refine ⟨t + (-s.2, -s.1), Or.inr ?_⟩
    rw [antitranspose_translate_eq, SkewGluing.translate_translate]
  · refine ⟨t + (-s.2, -s.1), Or.inl ?_⟩
    rw [antitranspose_translate_eq, SkewGluing.translate_translate, antitranspose_antitranspose]

/-- `IsTransportOf` is symmetric. -/
theorem isTransportOf_symm {T X : Diagram} (h : IsTransportOf T X) : IsTransportOf X T := by
  obtain ⟨t, rfl | rfl⟩ := h
  · exact ⟨-t, Or.inl (by rw [SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero])⟩
  · refine ⟨(t.2, t.1), Or.inr ?_⟩
    rw [antitranspose_translate_eq, antitranspose_antitranspose, SkewGluing.translate_translate]
    have : (t.2, t.1) + (-t.2, -t.1) = (0 : ℤ × ℤ) := by ext <;> simp
    rw [this, SkewGluing.translate_zero]

/-- **The shift on a counterpart with a coincident chart on a line outer.** -/
theorem counterpart_shift_coin {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S P Q T : Diagram} {χS ρ ρ' : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hsrc : CoincidentSource c S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsSourceMinimal Q) (hQn : Q.card = n)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hk : markKind ρ.ω = .coincident) (hρ' : ρ'.IsProperLegal) (hρ'P : ρ'.IsChartOf P)
    (hper' : ρ'.period = ((A * g : ℕ) : ℤ)) (hline : IsLine ρ.D) (hTQ : IsTransportOf T Q) :
    ShiftOn T (B * g) u ((L - B) * g) := by
  have hfr := hsrc.frame
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ.1 hρ.2.1
  obtain ⟨-, hwid⟩ := counterpart_heights_coin c hnd hcase hsrc hSP hPc hρ.1 hρ.2.1 hQn hs hper
    hk hρ' hρ'P hper'
  -- the outer has `L / B` cells
  have hspQ : span Q = L * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hfr.span_eq]
  have hsc := span_compose hρ.1.1 hρ.1.2.2.2
  have hpar : span ρ.parent = span Q := by
    obtain ⟨t, ht⟩ := hρ.2.1; rw [ht, span_translate]
  change ((span ρ.parent : ℕ) : ℤ) = _ at hsc
  rw [hpar, hspQ, hwid] at hsc
  have hpp : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
  rw [hpp] at hsc
  have hmB : span ρ.D * B = L := by
    have h1 : ((L * g : ℕ) : ℤ) = ((span ρ.D * B * g : ℕ) : ℤ) := by push_cast at hsc ⊢; linarith
    have h2 : L * g = span ρ.D * B * g := by exact_mod_cast h1
    exact (Nat.eq_of_mul_eq_mul_right hg h2).symm
  have hm1 : 1 ≤ span ρ.D := by
    have := two_le_span_of_two_le_card hρ.1.1 hρ.1.2.1; omega
  -- the row frame and the shift there
  obtain ⟨S', χ₁, hS'Q, cr⟩ := coin_row_frame hρ hk hline
  obtain ⟨⟨hD, -, hE2, hω⟩, ⟨t, hSt⟩, -⟩ := cr.minimal
  have hord : ¬ χ₁.ω.case.IsMixed := by rw [cr.case_a]; simp [AttachCase.IsMixed]
  have hper₁ : χ₁.ω.period = ((B * g : ℕ) : ℤ) := by rw [cr.period]; exact hper
  have hsh := chart_shift_mem (u := u) hD hE2 hω hord cr.outer_row hSt cr.outer_span hm1 hper₁
    (by rw [cr.width]; exact hwid)
  have e : (span ρ.D - 1) * (B * g) = (L - B) * g := by
    rw [← hmB, Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  rw [e] at hsh
  have hS'ne : S'.Nonempty := by
    rw [hSt]; exact ((hω.isConnectedSkew_compose hD).2.1).image _
  exact (show ShiftOn S' (B * g) u ((L - B) * g) from hsh).of_transport hS'ne
    (isTransportOf_trans hTQ (isTransportOf_symm hS'Q))

/-- **The two-coincident counterpart shift**, once the counterpart outer is a line. -/
theorem counterpart_shift_two (hR : CounterpartRibbonLineTwo) {n : ℕ} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') {S T : Diagram} {χS : Chart}
    {A B g u m j k L r : ℕ} (hnd : ¬ c.q ∣ c.p) (hk : markKind χ.ω = .coincident)
    (hk' : markKind χ'.ω = .coincident) (hsrc : CoincidentSource c S χS A B g u m j k L r)
    (hT : CounterpartOf c S T B g) : ShiftOn T (B * g) u ((L - B) * g) := by
  have hcase : CoincidentCase c := Or.inr ⟨hk, hk'⟩
  have hfr := hsrc.frame
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  obtain ⟨hR1, hR2⟩ := hR c S χS A B g u m j k L r hnd hk hk' hsrc
  obtain ⟨t, t', ⟨hq, h⟩ | ⟨hp, h⟩⟩ := hT
  · have hTH : IsTransportOf T H := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨-, hSF, hpA, -, -⟩ | ⟨-, -, hqA, -, -⟩
    · have hI := counterpart_outer_ribbon c hnd hcase hsrc hSF hFc c.minH.1 c.minH.2.1 c.schur hq
      have hline := hR1 hSF hq (coincident_ordinary c.minH.1.2.2.2 hk') hI
      exact counterpart_shift_coin c hnd hcase hsrc hSF hFc c.minH hHn c.schur hq hk'
        c.minF.1 c.minF.2.1 hpA hline hTH
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hqA.symm.trans hq)).elim
  · have hTF : IsTransportOf T F := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨-, -, hpA, -, -⟩ | ⟨-, hSH, hqA, -, -⟩
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hpA.symm.trans hp)).elim
    · have hI := counterpart_outer_ribbon c hnd hcase hsrc hSH hHc c.minF.1 c.minF.2.1
        c.schur.symm hp
      have hline := hR2 hSH hp (coincident_ordinary c.minF.1.2.2.2 hk) hI
      exact counterpart_shift_coin c hnd hcase hsrc hSH hHc c.minF c.area c.schur.symm hp hk
        c.minH.1 c.minH.2.1 hqA hline hTF

/-- **`CounterpartShift` in the one-coincident regime** (`lem:one-coincident-entry`, "The row
coding has only the initial `t` correction and terminal `M a g + s = L g + t` correction.  Both
are outside the internal marked bands"), a named input. -/
def CounterpartShiftOne : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → OneCoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g →
      ShiftOn T (B * g) u ((L - B) * g)

/-- **`CounterpartShift`** from the two-coincident line outer and the one-coincident shift. -/
theorem counterpartShift_of (hR : CounterpartRibbonLineTwo) (h1 : CounterpartShiftOne) :
    CounterpartShift := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS T hT
  rcases hcase with h | ⟨hk, hk'⟩
  · exact h1 c S χS A B g u m j k L r hnd h hS T hT
  · exact counterpart_shift_two hR c hnd hk hk' hS hT

/-- **`IndicatorSeamEquality`** from the two-coincident line outer and the three one-coincident
counterpart inputs. -/
theorem indicatorSeamEquality_of_parts (hR : CounterpartRibbonLineTwo)
    (hH1 : CounterpartHeightsOne) (hB1 : CounterpartBandSingleOne) (hS1 : CounterpartShiftOne) :
    IndicatorSeamEquality :=
  indicatorSeamEquality_of_one hH1 hB1 (counterpartShift_of hR hS1)

/-! ### The class seam equality with two coincident marks -/

/-- **The class seam equality, two coincident marks** (`lem:mark-pair`, "Setting those symbols to
`1, 0` gives the entire canonical polynomial of the actual `L`-cell ribbon cut precisely at
class-`A` positions"): the class positions of the source and of its counterpart carry ribbons with
one canonical polynomial.  No line outer is used: this is the input from which `lem:mark-pair`
derives the line outers. -/
theorem classSeamEquality_two {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S T : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hk : markKind χ.ω = .coincident) (hk' : markKind χ'.ω = .coincident)
    (hS : CoincidentSource c S χS A B g u m j k L r) (hT : CounterpartOf c S T B g) (φ : Lambda) :
    ribQ (classCuts S g u L φ) L = ribQ (classCuts T g u L φ) L := by
  have hcase : CoincidentCase c := Or.inr ⟨hk, hk'⟩
  have hfr := hS.frame
  have hH := coincident_heights coincidentCoreChain c hnd hcase hS
  obtain ⟨hHT, h1T⟩ := counterpart_parts_two c hnd hk hk' hS hT
  have hL : 0 < L := by have := hfr.add_le; have := hfr.A_two; omega
  have he := cellSchur_counterpart c hS hT
  have hspT : span T = L * g + u := by
    rw [← span_eq_of_cellSchur_eq hH.1 hHT.1 he, hfr.span_eq]
  obtain ⟨Φ, q, hΦ, hq, hE⟩ := topSeamForm S g u L hH hfr.width_two hL hfr.span_eq
    (fun i hi0 hiL => source_band_single hnd hcase hS hi0 hiL)
  obtain ⟨Φ', q', -, hq', hE'⟩ := topSeamForm T g u L hHT hfr.width_two hL hspT h1T
  have heq := seamSum_eq_of_forms (Φ' := Φ') hΦ (by rw [← hE, ← hE', he])
  exact ribQ_classCuts_eq_of_ports hH.1.1 (counterpartOf_skew c hT) hfr.width_two
    (fun i hi0 hiL => source_band_single hnd hcase hS hi0 hiL) h1T q q' hq hq' heq φ

end SkewRibbonPeriod
