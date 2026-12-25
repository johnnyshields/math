/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RestorationAssembly.lean (cited tensor)
import SkewRestorationClock.Probes.Pitch
import SkewRestorationTensor.RibbonRestorationAll
import SkewRestorationTensor.RowVariation
import SkewRestorationTensor.ColumnRestoration
import SkewRestorationTensor.PlacedAssembly

/-!
# Assembly of `thm:restoration` and `cor:fiber`

Formalizes the induction of `sec:transfer`: `thm:restoration` by strong induction on the area of the
parent at fixed pitch `p`, one proper chart given.  The step splits into

* a line inner (`restore_of_row_inner`, `restore_of_column_inner`), produced;
* a ribbon outer (`restore_ribbon_of_spanning_case`), produced except for the spanning case of the
  head inclusions, the input `RibbonSpanningHeadInclusions`;
* a nonribbon outer, from the two inputs `NonribbonPrivate` (the mate has a literal inner `K` whose
  words fill every private interval, from the matched components, `lem:cell` and the calibration) and
  `NonribbonNative` (at most two labeled residues of the head phases vary, `lem:free-heads`).  Each
  consumes the induction hypothesis at strictly smaller areas.

The final combination (`varies_le_two_of_private_native`), the passage to
`restore_of_at_most_two_slots`, the induction, and the conditional assembly for `thm:restoration`
and class equality in `cor:fiber` are proved here.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-! ### Statements -/

/-- The conclusion of `thm:restoration` for one chart `χ` of `F` and one specified mate `H`. -/
def RestorationConclusion (F : Diagram) (χ : Chart) (p : ℕ) (H : Diagram) : Prop :=
  (diagramVariesSet H p).card = 2 ∧
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
      ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
      2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card

/-- `thm:restoration` at pitch `p` for parents of area `n`: every proper chart of every such parent,
every connected Schur mate. -/
def RestorationAt (p n : ℕ) : Prop :=
  ∀ (F : Diagram) (χ : Chart), χ.IsProperLegal → χ.period = p → χ.IsChartOf F → F.card = n →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F → RestorationConclusion F χ p H

/-- Feed an area induction over all pitches into the charted-component lemmas. -/
theorem pitchAt_of_restorationAt {n : ℕ} (h : ∀ p, RestorationAt p n) :
    SkewRestorationClock.Ribbon.ThmPitchAt n := by
  intro F χ p hχ hch hn H hH hS
  obtain ⟨h2, ψ, hψ, hchH, hpψ, hw, hM, hE, hD1, hD2, hE1, hE2⟩ :=
    h p F χ hχ.1 hχ.2 hch hn H hH hS
  exact ⟨h2, ψ, ⟨hψ, hpψ⟩, hchH, hw, hM, hE, hD1, hD2, hE1, hE2⟩

/-- The ribbon predicate on the outer of a chart. -/
def IsRibbonOuter (D : Diagram) : Prop := ∀ j, j < span D → heightB D j = 1

/-! ### The open interfaces -/

/-- **The spanning case of the head inclusions of `lem:ribbon`** (some internal source pair has a
spanning member).  Produced by the lane for `lem:ribbon` with spanning and mixed heads; consumed in
`restore_ribbon_of_spanning_case`. -/
def RibbonSpanningHeadInclusions : Prop :=
  ∀ {F H : Diagram} {χ : Chart} {p : ℕ}, IsConnectedSkew F → IsConnectedSkew H →
    cellSchur F = cellSchur H → χ.IsProperLegal → χ.IsChartOf F → χ.period = p →
    (∀ j, j < span χ.D → heightB χ.D j = 1) → 0 < χ.ω.width →
    (∃ t, 1 ≤ t ∧ t < span χ.D ∧
      (ribbonActualHead (cellProfile F).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0 ∨
        ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width t 0
          (Fin.last χ.ω.width) ≠ 0)) →
    (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
      support (wordX (rotate H)) (wordY (rotate H)) l k ≤
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p))

/-- The words of `H` on every private interval `[i p + w + 1, i p + p - 1]`, `i < M`, are those of
`K` at the same phases. -/
def PrivateBitsFromK (p w M : ℕ) (H K : Diagram) : Prop :=
  ∀ i, i < M → ∀ r, w < r → r < p →
    wordX H (i * p + r) = wordX K r ∧ wordY H (i * p + r) = wordY K r

/-- **The private positions of a nonribbon mate.**  Under the induction hypothesis at all smaller
areas, the mate of a nonribbon chart has a literal inner `K` whose words fill every private
interval.  The producing lanes: the matched large components and the literal inner `K`
(`LargeIntervalMatches`, `LargeIntervalGrid`, `IncidentWindows`: item N1), the mark on `K` (a noncell
child gives it by the induction hypothesis; all-cell and positive width is `lem:cell`: item N2), and
the trial with its calibration and private return (item N3). -/
def NonribbonPrivate (p : ℕ) : Prop :=
  ∀ n : ℕ, (∀ m < n, RestorationAt p m) →
    ∀ (F : Diagram) (χ : Chart), χ.IsProperLegal → χ.period = p → χ.IsChartOf F → F.card = n →
      ¬ IsRibbonOuter χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
        ∃ K : Diagram, PrivateBitsFromK p χ.ω.width (span χ.D) H K

/-- At most two labeled residues of the head phases `r ≤ w` of `H` vary modulo `p`. -/
def NativeSlots (p w : ℕ) (H : Diagram) : Prop :=
  ∃ S : Finset (Label × ℕ), S.card ≤ 2 ∧
    ∀ a : Label × ℕ, a.2 ≤ w → a ∈ diagramVariesSet H p → a ∈ S

/-- **The head phases of a nonribbon mate** (`lem:free-heads`, with the covered heads' prescribed
bits): under the induction hypothesis at smaller areas, at most two labeled residues of the phases
`r ≤ w` vary.  The producing lane is item N4, using the mark and calibration of N1 to N3. -/
def NonribbonNative (p : ℕ) : Prop :=
  ∀ n : ℕ, (∀ m < n, RestorationAt p m) →
    ∀ (F : Diagram) (χ : Chart), χ.IsProperLegal → χ.period = p → χ.IsChartOf F → F.card = n →
      ¬ IsRibbonOuter χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
        NativeSlots p χ.ω.width H

/-! ### The combination step -/

/-- Words of `H` on a private interval are constant along the residue class when they are those of
`K`: no labeled residue in a private phase varies. -/
theorem not_varies_of_private {H K : Diagram} {p w M : ℕ} (hspan : span H = M * p + w)
    (hpriv : PrivateBitsFromK p w M H K) (ℓ : Label) {r : ℕ} (hr : w < r) (hrp : r < p) :
    ¬ Varies (span H) p (wordX H) (wordY H) ℓ r := by
  rw [not_varies_iff]
  have key : ∀ i, i ≤ span H → i % p = r →
      word (wordX H) (wordY H) ℓ i = word (wordX K) (wordY K) ℓ r := by
    intro i hi hir
    have hp : 0 < p := by omega
    have hdecomp : i = (i / p) * p + r := by
      have := Nat.div_add_mod i p
      rw [hir] at this
      linarith [mul_comm p (i / p)]
    have hlt : i / p < M := by
      by_contra hge
      push Not at hge
      have : M * p ≤ (i / p) * p := Nat.mul_le_mul_right p hge
      omega
    obtain ⟨hx, hy⟩ := hpriv (i / p) hlt r hr hrp
    rw [hdecomp]
    cases ℓ <;> simp [word, hx, hy]
  intro i j hi hj hir hjr
  rw [key i hi hir, key j hj hjr]

/-- **At most two labeled residues vary**, from the private words and the head phases. -/
theorem varies_le_two_of_private_native {H K : Diagram} {p w M : ℕ}
    (hspan : span H = M * p + w) (hpriv : PrivateBitsFromK p w M H K)
    (hnat : NativeSlots p w H) : (diagramVariesSet H p).card ≤ 2 := by
  obtain ⟨S, hS, hsub⟩ := hnat
  refine le_trans (Finset.card_le_card (fun a ha => ?_)) hS
  by_cases hw : a.2 ≤ w
  · exact hsub a hw ha
  · exfalso
    have ha' := Finset.mem_filter.mp ha
    have hr : a.2 < p := (Finset.mem_range.mp (Finset.mem_product.mp ha'.1).2)
    exact not_varies_of_private hspan hpriv a.1 (by omega) hr ha'.2

/-! ### Refinement of `NonribbonPrivate` by lane -/

section Refinement

/-- **The marked literal inner** (items N1 and N2).  Under the induction hypothesis, for a
nonribbon chart and a connected mate there is a literal inner `K`, related to the mate's large
components by the relation `R F χ H K` (the first and last windows of each large occurrence are the
directed windows of `K`), together with a legal mark of pitch `p` and the width of `χ` on `K`.  A
noncell large component gives the mark through the induction hypothesis; with only cell components
and positive width it is `lem:cell`. -/
def NonribbonMarkedInner (p : ℕ) (R : Diagram → Chart → Diagram → Diagram → Prop) : Prop :=
  ∀ n : ℕ, (∀ m < n, RestorationAt p m) →
    ∀ (F : Diagram) (χ : Chart), χ.IsProperLegal → χ.period = p → χ.IsChartOf F → F.card = n →
      ¬ IsRibbonOuter χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
        ∃ K : Diagram, R F χ H K ∧ ∃ ω : MarkedInner, ω.IsLegal ∧ ω.E = K ∧
          ω.period = (p : ℤ) ∧ ω.width = χ.ω.width

/-- **The trial, its calibration and the private return** (item N3): a literal inner `K` of the
large components of the mate with a legal mark of pitch `p` and width `w` fixes the words of `H` on
every private interval. -/
def NonribbonPrivateReturn (p : ℕ) (R : Diagram → Chart → Diagram → Diagram → Prop) : Prop :=
  ∀ n : ℕ, (∀ m < n, RestorationAt p m) →
    ∀ (F : Diagram) (χ : Chart), χ.IsProperLegal → χ.period = p → χ.IsChartOf F → F.card = n →
      ¬ IsRibbonOuter χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
        ∀ K : Diagram, R F χ H K → ∀ ω : MarkedInner, ω.IsLegal → ω.E = K →
          ω.period = (p : ℤ) → ω.width = χ.ω.width →
            PrivateBitsFromK p χ.ω.width (span χ.D) H K

/-- `NonribbonPrivate` from the marked literal inner and the private return. -/
theorem nonribbonPrivate_of_marked_inner_return {p : ℕ}
    {R : Diagram → Chart → Diagram → Diagram → Prop} (hM : NonribbonMarkedInner p R)
    (hR : NonribbonPrivateReturn p R) : NonribbonPrivate p := by
  intro n ih F χ hχ hp hch hn hribbon H hH hS
  obtain ⟨K, hK, ω, hω, hE, hper, hw⟩ := hM n ih F χ hχ hp hch hn hribbon H hH hS
  exact ⟨K, hR n ih F χ hχ hp hch hn hribbon H hH hS K hK ω hω hE hper hw⟩

end Refinement

/-! ### The induction -/

/-- The parent of a proper chart is connected. -/
theorem isConnectedSkew_of_chart {F : Diagram} {χ : Chart} (hχ : χ.IsProperLegal)
    (hF : χ.IsChartOf F) : IsConnectedSkew F := by
  obtain ⟨t, ht⟩ := hF
  rw [ht]
  exact isConnectedSkew_translate t (hχ.2.2.2.isConnectedSkew_compose hχ.1)

/-- Restoration at area `n` from the nonribbon two-slot bound at that area. -/
theorem restorationAt_of_nonribbon {p n : ℕ} (hrib : RibbonSpanningHeadInclusions)
    (hstep : ∀ (F : Diagram) (χ : Chart), χ.IsProperLegal → χ.period = p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbonOuter χ.D → ∀ H : Diagram, IsConnectedSkew H →
      cellSchur H = cellSchur F → (diagramVariesSet H p).card ≤ 2) :
    RestorationAt p n := by
  intro F χ hχ hp hch hn H hH hS
  have hFc := isConnectedSkew_of_chart hχ hch
  by_cases hrow : ∃ i : ℤ, ∀ x ∈ χ.ω.E, x.1 = i
  · exact restore_of_row_inner hχ hp hch hrow hH hS
  by_cases hcol : ∃ j : ℤ, ∀ x ∈ χ.ω.E, x.2 = j
  · exact restore_of_column_inner hχ hp hch hcol hH hS
  by_cases hribbon : IsRibbonOuter χ.D
  · exact restore_ribbon_of_spanning_case hFc hH hS.symm hχ hch hp hribbon
      (fun hw hex => hrib hFc hH hS.symm hχ hch hp hribbon hw hex)
  · exact restore_of_at_most_two_slots hχ hp hch hH hS
      (hstep F χ hχ hp hch hn hribbon H hH hS)

/-- **The induction step of `thm:restoration`.** The nonribbon inputs use restoration only at
areas strictly below `n`. -/
theorem restorationAt_of_below {p n : ℕ} (hrib : RibbonSpanningHeadInclusions)
    (hpriv : NonribbonPrivate p) (hnat : NonribbonNative p)
    (ih : ∀ m < n, RestorationAt p m) : RestorationAt p n := by
  apply restorationAt_of_nonribbon hrib
  intro F χ hχ hp hch hn hribbon H hH hS
  obtain ⟨K, hK⟩ := hpriv n ih F χ hχ hp hch hn hribbon H hH hS
  have hnat' := hnat n ih F χ hχ hp hch hn hribbon H hH hS
  have hspanF := (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hspanH :=
    (span_eq_of_cellSchur_eq hH (isConnectedSkew_of_chart hχ hch) hS).trans hspanF
  exact varies_le_two_of_private_native hspanH hK hnat'

/-- **`thm:restoration` at every area of the parent at pitch `p`**, from the interfaces. -/
theorem restorationAt_of_inputs (hrib : RibbonSpanningHeadInclusions) (p : ℕ)
    (hpriv : NonribbonPrivate p) (hnat : NonribbonNative p) : ∀ n, RestorationAt p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact restorationAt_of_below hrib hpriv hnat ih

/-! ### Headline wrappers -/

/-- **`thm:restoration`** for a proper chart of pitch `p` and every connected mate, from the
interfaces: exactly two labeled residues vary, and the mate has a proper chart of pitch `p`, the same
overlap span and the stated spans and areas. -/
theorem restoration_of_inputs (hrib : RibbonSpanningHeadInclusions) {p : ℕ}
    (hpriv : NonribbonPrivate p) (hnat : NonribbonNative p) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hch : χ.IsChartOf F)
    (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    RestorationConclusion F χ p H :=
  restorationAt_of_inputs hrib p hpriv hnat F.card F χ hχ hp hch rfl H hH hS

/-- The variation bound on every connected Schur mate of the parent of a proper chart. -/
theorem variation_of_inputs (hrib : RibbonSpanningHeadInclusions) {p : ℕ}
    (hpriv : NonribbonPrivate p) (hnat : NonribbonNative p) {χ : Chart}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) :
    ∀ H, connectedClass (cellSchur χ.parent) H → (diagramVariesSet H p).card ≤ 2 := by
  intro H hH
  have hch : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  exact (restoration_of_inputs hrib hpriv hnat hχ hp hch hH.1 hH.2).1.le

/-- **`cor:fiber`**: with no divisor `g` of `p`, `1 < g < p`, a proper pitch of the inner, the whole
connected Schur class is the prescribed marked fiber. -/
theorem fiber_class_eq_of_inputs (hrib : RibbonSpanningHeadInclusions) {p : ℕ}
    (hpriv : NonribbonPrivate p) (hnat : NonribbonNative p) {χ : Chart}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_class_eq_of_divisor_free_and_variation hχ hp free
    (variation_of_inputs hrib hpriv hnat hχ hp)

end SkewRestorationTensor
