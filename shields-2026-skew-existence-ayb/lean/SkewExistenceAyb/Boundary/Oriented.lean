/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.NativeSupport
import SkewExistenceAyb.Boundary.PairedInput

/-!
# The statements of the oriented induction

Formalizes `shields-2026-skew-existence-ayb.tex`, «The oriented induction and two changes of
label» (`sec:induction`): the statements of `thm:oriented` and `thm:first-mark` and their
restrictions to smaller spans, as propositions.  Nothing here asserts them.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words

/-- `B` is `A` up to translation. -/
def IsTranslate (A B : Diagram) : Prop := ∃ v, B = SkewGluing.translate v A

/-- An ordinary coequal pair that is neither identical nor turns. -/
structure IsNonrotationPair (F G : Diagram) : Prop where
  left : IsConnectedSkew F
  right : IsConnectedSkew G
  coequal : cellSchur F = cellSchur G
  not_same : ¬ IsTranslate F G
  not_turn : ¬ IsTranslate (rotate F) G

/-- `F` and `G` have a common template at `b`: the same span, and all but two slots constant
with a common constant on both words. -/
def CommonTemplate (b : ℕ) (F G : Diagram) : Prop :=
  span F = span G ∧ ∃ S : Finset (Label × ℕ), S.card ≤ 2 ∧
    ∀ (ℓ : Label) (r : ℕ), r < b → (ℓ, r) ∉ S → ∃ c : ℤ, ∀ i ≤ span F, i % b = r →
      word (wordX F) (wordY F) ℓ i = c ∧ word (wordX G) (wordY G) ℓ i = c

theorem CommonTemplate.symm {b : ℕ} {F G : Diagram} (h : CommonTemplate b F G) :
    CommonTemplate b G F := by
  obtain ⟨hs, S, hS, hc⟩ := h
  refine ⟨hs.symm, S, hS, fun ℓ r hr hv => ?_⟩
  obtain ⟨c, hc⟩ := hc ℓ r hr hv
  exact ⟨c, fun i hi hir => (hc i (hs ▸ hi) hir).symm⟩

theorem CommonTemplate.card_variesSet_le {b : ℕ} {F G : Diagram} (h : CommonTemplate b F G) :
    (diagramVariesSet F b).card ≤ 2 := by
  obtain ⟨-, S, hS, hc⟩ := h
  refine (Finset.card_le_card fun v hv => ?_).trans hS
  obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
  by_contra hvS
  obtain ⟨c, hc⟩ := hc v.1 v.2 hr hvS
  refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
  rw [(hc i hi hir).1, (hc j hj hjr).1]

/-- **A common template at `2 ≤ b ≤ N / 2` gives a proper chart at `b` on each member**
(`lem:two-positions`). -/
theorem CommonTemplate.exists_chart {b : ℕ} {F G : Diagram} (h : CommonTemplate b F G)
    (hF : IsConnectedSkew F) (hb : 2 ≤ b) (hbN : b ≤ span F / 2) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  have hM : 2 ≤ span F / b := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hN : span F = span F / b * b + span F % b := by
    rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  obtain ⟨-, χ, h1, h2, h3, -⟩ :=
    two_positions hF hb hM (Nat.mod_lt _ (by omega)) hN h.card_variesSet_le
  exact ⟨χ, h1, h2, h3⟩

/-- `ord_z (U_B / U_A - 1) < b`: the two inputs differ below `b`. -/
def LagLt {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (b : ℕ) : Prop :=
  ∃ i < b, uA hB i ≠ uA hA i

/-- The conclusion of `thm:oriented` for the pair `(F, G)`: a reading `B` of the mate and a pitch
`2 ≤ b ≤ N / 2` such that `F`, `B` have a common template at `b` and the lag against the turn
`B*` is below `b`. -/
def OrientedConclusion (F G : Diagram) (hF : IsConnectedSkew F) : Prop :=
  ∃ (B : Diagram) (hB : IsConnectedSkew B) (b : ℕ),
    (B = G ∨ B = rotate G) ∧ 2 ≤ b ∧ b ≤ span F / 2 ∧ CommonTemplate b F B ∧
      LagLt hF (isConnectedSkew_rotate hB) b

/-- `thm:oriented` at span `N`. -/
def OrientedAt (N : ℕ) : Prop :=
  ∀ (F G : Diagram) (h : IsNonrotationPair F G), span F = N → OrientedConclusion F G h.left

/-- `E_{<N}`: `thm:oriented` at all strictly smaller spans. -/
def OrientedBelow (N : ℕ) : Prop := ∀ n < N, OrientedAt n

/-- `thm:first-mark` at span `N`: a connected diagram with a mate outside its turn pair has a
proper chart. -/
def FirstMarkAt (N : ℕ) : Prop :=
  ∀ (F G : Diagram), IsNonrotationPair F G → span F = N →
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F

/-- `F_{<N}`: `thm:first-mark` at all strictly smaller spans. -/
def FirstMarkBelow (N : ℕ) : Prop := ∀ n < N, FirstMarkAt n

/-- The oriented form gives the first composition at the same span. -/
theorem OrientedAt.firstMarkAt {N : ℕ} (h : OrientedAt N) : FirstMarkAt N := by
  intro F G hFG hN
  obtain ⟨B, -, b, -, hb, hbN, ht, -⟩ := h F G hFG hN
  obtain ⟨χ, h1, h2, -⟩ := ht.exists_chart hFG.left hb hbN
  exact ⟨χ, h1, h2⟩

/-- A nonliteral coequal pair has a lag `0 < D < N`, the first index at which the inputs
differ. -/
theorem exists_lag {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hne : ¬ IsTranslate A B) :
    ∃ D, 0 < D ∧ D < span A ∧ uA hB D ≠ uA hA D ∧ ∀ i < D, uA hB i = uA hA i := by
  have hspan : span A = span B := (coequal_invariants hA hB h).1
  have hex : ∃ D, uA hB D ≠ uA hA D := by
    by_contra hc
    push Not at hc
    exact hne (eq_translate_of_uA_eq hA hB hspan (funext fun k => (hc k).symm))
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex, fun i hi => ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, uA_zero, uA_zero] at this
    exact this rfl
  · by_contra hc
    have := Nat.find_spec hex
    rw [uA_of_le hA (not_lt.mp hc), uA_of_le hB (hspan ▸ not_lt.mp hc)] at this
    exact this rfl
  · exact not_not.mp (Nat.find_min hex hi)

end SkewExistenceAyb
