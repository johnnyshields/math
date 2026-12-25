/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LargeIntervalMatches.lean (cited tensor)
import SkewRestorationTensor.CornerSkewBridge
import CornerGluing.CofactorAssembly
import CornerGluing.SchurAssociates
import Mathlib.RingTheory.Multiplicity
import SkewRestorationClock.Words.Ports
import SkewGluing.OlsonHarris.Plan.Assemble
import SkewGluing.OlsonHarris.Plan.EdgeCase.Counts
import SkewGluing.OlsonHarris.Plan.EdgeCase.Pieces
import SkewGluing.OlsonHarris.Plan.MarkFacts.Translate
import SkewRestorationTensor.PrefixProjection

/-!
# Large intervals of the proper square

The positive intervals of the actual proper square are the connected components of the southeast
interior (`shields-2026-skew-restoration-tensor.tex#sec:transfer`). The chart words locate each
literal composed child; equality of interior cofactors matches its occurrence to one on the mate.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
open scoped BigOperators

/-- A maximal positive component of the weak proper word, with its closing seat included. -/
structure PositiveInterval (D : Diagram) (a b : ℕ) : Prop where
  start_pos : 0 < a
  start_lt_end : a < b
  end_lt_span : b < span D
  before : heightB D (a - 1) = 1
  after : heightB D b = 1
  inside : ∀ k, a ≤ k → k < b → 1 < heightB D k

/-- The first seat of a literal southeast component, on its parent's content board. -/
def componentStart (D C : Diagram) : ℕ := (minContent C - minContent D).toNat

private theorem mem_interior_diagonal {D : Diagram} (hD : IsConnectedSkew D)
    {k r : ℤ} (hk : k ∈ contents D) :
    (r, r + k) ∈ CornerGluing.diagramInterior D ↔ diagLo D k ≤ r ∧ r < diagHi D k := by
  have hd := isConnectedSkew_iff_diagonal.mp hD
  have hshift : (r, r + k) + CornerGluing.eCell = (r + 1, r + 1 + k) := by
    ext <;> simp [CornerGluing.eCell, add_right_comm]
  rw [CornerGluing.diagramInterior, Finset.mem_filter, hshift, hd.mem_iff, hd.mem_iff]
  simp only [hk, true_and]
  omega

private theorem interior_content_iff_height {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℕ} (hk : k < span D) :
    minContent D + k ∈ contents (CornerGluing.diagramInterior D) ↔ 1 < heightB D k := by
  have hs := span_eq_of_isConnectedSkew hD
  have hm : minContent D + k ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
  rw [mem_contents_iff, heightB_eq_height hD hk]
  simp only [mem_interior_diagonal hD hm, height]
  exact ⟨fun ⟨_, hl, hh⟩ => by omega, fun h => ⟨_, le_rfl, by omega⟩⟩

private theorem component_content_endpoints {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    minContent D < minContent C ∧ maxContent C < maxContent D := by
  have hn := (CornerGluing.isEdgeConnected_component hC).1
  obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp (minContent_mem hn)
  obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp (maxContent_mem hn)
  rw [← hxk, ← hyk]
  exact ⟨(CornerGluing.interior_content_strict hD (CornerGluing.component_subset hC hx)).1,
    (CornerGluing.interior_content_strict hD (CornerGluing.component_subset hC hy)).2⟩

private theorem same_component_of_near_contents {I C C' : Diagram} (hI : IsSkew I)
    (hC : C ∈ CornerGluing.edgeComponents I) (hC' : C' ∈ CornerGluing.edgeComponents I)
    {x y : ℤ × ℤ} (hx : x ∈ C) (hy : y ∈ C')
    (h₁ : content x ≤ content y + 1) (h₂ : content y ≤ content x + 1) : C = C' := by
  apply CornerGluing.component_eq_of_reach hC hC' hx hy
  exact Plan.diagReach_of_content_le_one hI
    (CornerGluing.component_subset hC hx) (CornerGluing.component_subset hC' hy) h₂ h₁

private theorem outside_component_content {D C : Diagram} (hI : IsSkew D)
    (hC : C ∈ CornerGluing.edgeComponents D) {k : ℤ}
    (hk : k = minContent C - 1 ∨ k = maxContent C + 1) : k ∉ contents D := by
  intro h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
  have hxm : x ∈ (CornerGluing.edgeComponents D).biUnion id := by
    rw [CornerGluing.biUnion_edgeComponents]; exact hx
  obtain ⟨C', hC', hx'⟩ := Finset.mem_biUnion.mp hxm
  change x ∈ C' at hx'
  have hn := (CornerGluing.isEdgeConnected_component hC).1
  rcases hk with hk | hk
  · obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp (minContent_mem hn)
    have he := same_component_of_near_contents hI hC hC' hy hx' (by omega) (by omega)
    have := minContent_le (content_mem_contents (he.symm ▸ hx'))
    omega
  · obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp (maxContent_mem hn)
    have he := same_component_of_near_contents hI hC hC' hy hx' (by omega) (by omega)
    have := le_maxContent (content_mem_contents (he.symm ▸ hx'))
    omega

/-- Each actual southeast component is the positive interval at its content offset. -/
theorem component_positive_interval {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    PositiveInterval D (componentStart D C) (componentStart D C + span C) := by
  let a := componentStart D C
  have hI : IsSkew (CornerGluing.diagramInterior D) := CornerGluing.IsSkew.interior hD.1
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component hI hC
  have hsp := span_eq_of_isConnectedSkew hD
  have hspC := span_eq_of_isConnectedSkew hCc
  have hposC := SkewRestorationClock.Words.span_pos hCc
  obtain ⟨hlo, hhi⟩ := component_content_endpoints hD hC
  have haZ : (a : ℤ) = minContent C - minContent D := Int.toNat_of_nonneg (by omega)
  have ha : 0 < a := by omega
  have hb : a + span C < span D := by omega
  have hw := closedWord_wordX_wordY hD
  refine ⟨ha, by omega, hb, ?_, ?_, ?_⟩
  · have hp := hw.height_pos (a - 1) (by omega)
    have he : minContent D + ((a - 1 : ℕ) : ℤ) = minContent C - 1 := by omega
    have hn := outside_component_content hI hC (Or.inl he)
    have := mt (interior_content_iff_height hD (show a - 1 < span D by omega)).mpr hn
    change heightB D (a - 1) = 1
    change 0 < heightB D (a - 1) at hp
    omega
  · have hp := hw.height_pos (a + span C) hb
    have he : minContent D + ((a + span C : ℕ) : ℤ) = maxContent C + 1 := by omega
    have hn := outside_component_content hI hC (Or.inr he)
    have := mt (interior_content_iff_height hD hb).mpr hn
    change heightB D (a + span C) = 1
    change 0 < heightB D (a + span C) at hp
    omega
  · intro k hka hkb
    apply (interior_content_iff_height hD (hkb.trans hb)).mp
    have hm : minContent D + k ∈ contents C :=
      (isConnectedSkew_iff_diagonal.mp hCc).mem_contents_iff.mpr ⟨by omega, by omega⟩
    obtain ⟨r, hr⟩ := mem_contents_iff.mp hm
    exact mem_contents_iff.mpr ⟨r, CornerGluing.component_subset hC hr⟩

private theorem positive_interval_eq {D : Diagram} {a b c d : ℕ}
    (h : PositiveInterval D a b) (h' : PositiveInterval D c d) (ha : a ≤ c) (hc : c < b) :
    a = c ∧ b = d := by
  have hac : a = c := by
    by_contra hne
    have := h.inside (c - 1) (by omega) (by omega)
    have := h'.before
    omega
  subst c
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · by_contra! hlt
    have := h.inside d (Nat.le_of_lt h'.start_lt_end) hlt
    have := h'.after
    omega
  · by_contra! hlt
    have := h'.inside b (Nat.le_of_lt h.start_lt_end) hlt
    have := h.after
    omega

private theorem component_eq_of_start {D C C' : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D))
    (hC' : C' ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D))
    (he : componentStart D C = componentStart D C') : C = C' := by
  have hs := component_content_endpoints hD hC
  have hs' := component_content_endpoints hD hC'
  obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp
    (minContent_mem (CornerGluing.isEdgeConnected_component hC).1)
  obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp
    (minContent_mem (CornerGluing.isEdgeConnected_component hC').1)
  change (minContent C - minContent D).toNat = (minContent C' - minContent D).toNat at he
  exact CornerGluing.component_eq_of_content (CornerGluing.IsSkew.interior hD.1) hC hC' hx hy
    (show content x = content y by omega)

/-- Every actual positive interval has a unique literal component with those endpoints. -/
theorem positive_interval_iff_component {D : Diagram} (hD : IsConnectedSkew D) {a b : ℕ} :
    PositiveInterval D a b ↔ ∃! C,
      C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D) ∧
      componentStart D C = a ∧ componentStart D C + span C = b := by
  constructor
  · intro h
    have hm := (interior_content_iff_height hD (h.start_lt_end.trans h.end_lt_span)).mpr
      (h.inside a le_rfl h.start_lt_end)
    obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp hm
    have hi : x ∈ (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).biUnion id := by
      rw [CornerGluing.biUnion_edgeComponents]; exact hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hi
    change x ∈ C at hxC
    have hs := component_content_endpoints hD hC
    have hlo := minContent_le (content_mem_contents hxC)
    have hhi := le_maxContent (content_mem_contents hxC)
    have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
      (CornerGluing.IsSkew.interior hD.1) hC
    have hcspan := span_eq_of_isConnectedSkew hCc
    have hC' := component_positive_interval hD hC
    have ha : componentStart D C ≤ a := by unfold componentStart; omega
    have hb : a < componentStart D C + span C := by unfold componentStart; omega
    obtain ⟨he, he'⟩ := positive_interval_eq hC' h ha hb
    exact ⟨C, ⟨hC, he, he'⟩, fun C' h' => component_eq_of_start hD h'.1 hC (h'.2.1.trans he.symm)⟩
  · rintro ⟨C, ⟨hC, ha, hb⟩, _⟩
    rw [← hb, ← ha]
    exact component_positive_interval hD hC

/-- The components of the actual selected proper square are precisely the height intervals.
Here a cut means equal numbers of selected rows and columns through the cut seat. -/
theorem proper_positive_interval_iff {n a b : ℕ} (P : Profile n)
    (ha : 0 < a) (hab : a < b) (hb : b < Prof.span P) :
    let cut (k : ℕ) :=
      ((Finset.univ.image (Prof.properRow P)).filter
        (fun i : Fin (Prof.span P + 1) => i.val ≤ k)).card =
      ((Finset.univ.image (Prof.properCol P)).filter
        (fun i : Fin (Prof.span P + 1) => i.val ≤ k)).card
    PositiveInterval P.cells a b ↔ cut (a - 1) ∧ cut b ∧ ∀ k, a ≤ k → k < b → ¬ cut k := by
  have eqSpan : span P.cells = Prof.span P := Prof.span_cells
  dsimp only
  constructor
  · intro h
    refine ⟨(SkewRestorationClock.Domino.cut_iff_heightB P (by omega)).mpr h.before,
      (SkewRestorationClock.Domino.cut_iff_heightB P hb).mpr h.after, ?_⟩
    intro k hka hkb hc
    have := (SkewRestorationClock.Domino.cut_iff_heightB P (hkb.trans hb)).mp hc
    have := h.inside k hka hkb
    omega
  · rintro ⟨hleft, hright, hinside⟩
    refine ⟨ha, hab, by omega, (SkewRestorationClock.Domino.cut_iff_heightB P (by omega)).mp hleft,
      (SkewRestorationClock.Domino.cut_iff_heightB P hb).mp hright, ?_⟩
    intro k hka hkb
    have hn := mt (SkewRestorationClock.Domino.cut_iff_heightB P (hkb.trans hb)).mpr
      (hinside k hka hkb)
    have hp := (closedWord_wordX_wordY P.isConnectedSkew_cells).height_pos k (by omega)
    change 0 < heightB P.cells k at hp
    omega

private theorem component_diagonal_endpoints {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D))
    {k : ℤ} (hk : k ∈ contents C) :
    diagLo C k = diagLo D k ∧ diagHi C k = diagHi D k - 1 := by
  classical
  have hI : IsSkew (CornerGluing.diagramInterior D) := CornerGluing.IsSkew.interior hD.1
  obtain ⟨r, hr⟩ := mem_contents_iff.mp hk
  have hrI := CornerGluing.component_subset hC hr
  have hkD : k ∈ contents D := mem_contents_iff.mpr ⟨r, (Finset.mem_filter.mp hrI).1⟩
  have hrow := (mem_interior_diagonal hD hkD).mp hrI
  have hmem (i : ℤ) : (i, i + k) ∈ C ↔ diagLo D k ≤ i ∧ i < diagHi D k := by
    rw [← mem_interior_diagonal hD hkD]
    refine ⟨fun hi => CornerGluing.component_subset hC hi, fun hi => ?_⟩
    rw [CornerGluing.component_eq_of_mem hC hr, Finset.mem_filter]
    exact ⟨hi, Plan.diagReach_of_content_le_one hI hrI hi
      (by simp [content]) (by simp [content])⟩
  exact ⟨diagLo_eq_of ((hmem _).mpr ⟨le_rfl, by omega⟩) (fun i hi => ((hmem i).mp hi).1),
    diagHi_eq_of ((hmem _).mpr ⟨by omega, by omega⟩) (fun i hi => by
      have := ((hmem i).mp hi).2
      omega)⟩

/-- The literal component reads the selected words of the parent, including both cap seats. -/
theorem component_words {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D))
    {j : ℕ} (hj : j ≤ span C) :
    wordX C j = wordX D (componentStart D C + j) ∧
      wordY C j = wordY D (componentStart D C + j) := by
  let a := componentStart D C
  have h := component_positive_interval hD hC
  have hs := component_content_endpoints hD hC
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hD.1) hC
  have haZ : (a : ℤ) = minContent C - minContent D := Int.toNat_of_nonneg (by omega)
  have hw : ClosedWord (span D) (wordX D) (wordY D) := closedWord_wordX_wordY hD
  have hloc := closed_word_of_positive_component hw h.start_pos h.start_lt_end h.end_lt_span
    h.before h.after h.inside
  have hl : a + span C - a = span C := by omega
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [wordX_zero, wordY_zero, add_zero]
    simpa only [add_zero, eq_comm, and_comm] using hloc.cap_zero
  rcases hj.lt_or_eq with hjs | rfl
  · have hsp := span_eq_of_isConnectedSkew hCc
    have hm (i : ℤ) (hi : 0 ≤ i) (hi' : i < span C) : minContent C + i ∈ contents C :=
      (isConnectedSkew_iff_diagonal.mp hCc).mem_contents_iff.mpr ⟨by omega, by omega⟩
    have hL := component_diagonal_endpoints hD hC (hm j (by omega) (by omega))
    have hR := component_diagonal_endpoints hD hC (hm ((j : ℤ) - 1) (by omega) (by omega))
    have he : minContent C + (j : ℤ) = minContent D + ((a + j : ℕ) : ℤ) := by omega
    have he' : minContent C + (j : ℤ) - 1 = minContent C + ((j : ℤ) - 1) := by ring
    have hb : a + span C < span D := h.end_lt_span
    have hparent : a + j < span D := by omega
    rw [wordX_internal hj0 hjs, wordY_internal hj0 hjs,
      wordX_internal (by omega) hparent, wordY_internal (by omega) hparent]
    unfold bitA bitB
    change (diagHi C (minContent C + (j : ℤ) - 1) - diagHi C (minContent C + (j : ℤ)) =
      diagHi D (minContent D + ((a + j : ℕ) : ℤ) - 1) -
      diagHi D (minContent D + ((a + j : ℕ) : ℤ))) ∧ _
    rw [he', hR.2, hL.2, ← he, he']
    constructor
    · ring
    · rw [hR.1, hL.1]
  · rw [wordX_span hCc, wordY_span hCc]
    have hh := hloc.cap_span
    change wordY D (a + (a + span C - a)) = 0 ∧
      wordX D (a + (a + span C - a)) = 1 at hh
    rw [hl] at hh
    exact ⟨hh.2.symm, hh.1.symm⟩

/-- The proper inverse on an actual component has that component's terminal monic. -/
theorem component_terminal_corner {n : ℕ} (P : Profile n) {C : Diagram}
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)) :
    let a := componentStart P.cells C
    let b := a + span C
    let hb : b < Prof.span P := by
      change b < (P.xi 0).toNat
      rw [← Prof.span_cells]
      exact (component_positive_interval P.isConnectedSkew_cells hC).end_lt_span
    IsTerminalCorner (span C)
      (Prof.properPaddedInverse P ⟨a, by omega⟩ ⟨b, by omega⟩) := by
  let a := componentStart P.cells C
  let b := a + span C
  have h : PositiveInterval P.cells a b := component_positive_interval P.isConnectedSkew_cells hC
  have hb : b < Prof.span P := by
    change b < (P.xi 0).toNat
    rw [← Prof.span_cells]
    exact h.end_lt_span
  have hs : span C = b - a := by omega
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior P.isConnectedSkew_cells.1) hC
  have ht := proper_interval_terminal_corner P h.start_pos h.start_lt_end.le hb h.before h.after
    C hCc hs (fun j hj => component_words P.isConnectedSkew_cells hC (by omega))
  rw [← hs] at ht
  exact ht

/-- Cropping to an actual positive component gives the full padded inverse of its canonical
profile, with both endpoint seats retained. -/
theorem component_full_inverse_window {n : ℕ} (P : Profile n) {C : Diagram}
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells)) :
    let a := componentStart P.cells C
    let b := a + span C
    let hb : b ≤ Prof.span P := by
      change b ≤ (P.xi 0).toNat
      rw [← Prof.span_cells]
      exact (component_positive_interval P.isConnectedSkew_cells hC).end_lt_span.le
    ∃ hs : Prof.span (cellProfile C).2 = b - a,
      intervalBoard (show a ≤ b by omega) hb (Prof.properPaddedInverse P) =
        hs ▸ Prof.fullPaddedInverse (cellProfile C).2 := by
  let a := componentStart P.cells C
  let b := a + span C
  have h : PositiveInterval P.cells a b := component_positive_interval P.isConnectedSkew_cells hC
  have hb : b < Prof.span P := by
    change b < (P.xi 0).toNat
    rw [← Prof.span_cells]
    exact h.end_lt_span
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior P.isConnectedSkew_cells.1) hC
  let Q := (cellProfile C).2
  obtain ⟨t, ht⟩ := hCc.exists_translate_cells
  have ht' : C = translate t Q.cells := ht
  have hQ : span Q.cells = span C :=
    (SkewGluing.span_translate t).symm.trans (congrArg span ht').symm
  have hq : Prof.span Q = span C := (Prof.span_cells (P := Q)).symm.trans hQ
  have hs : Prof.span Q = b - a := by omega
  refine ⟨hs, proper_interval_eq_local_full P Q h.start_pos h.start_lt_end.le hb
    h.before h.after hs ?_ ?_⟩
  · intro j hj
    have he := (component_words P.isConnectedSkew_cells hC (j := j) (by omega)).1
    exact (SkewRestorationClock.Operators.wordX_translate t Q.isConnectedSkew_cells j).symm.trans
      ((congrArg (fun F => wordX F j) ht').symm.trans he)
  · intro j hj
    have he := (component_words P.isConnectedSkew_cells hC (j := j) (by omega)).2
    exact (SkewRestorationClock.Operators.wordY_translate t Q.isConnectedSkew_cells j).symm.trans
      ((congrArg (fun F => wordY F j) ht').symm.trans he)

open scoped Classical in
/-- A proper-word component occurrence, counted once per literal component. -/
noncomputable def largeComponents (p : ℕ) (D : Diagram) : Finset Diagram :=
  (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).filter (fun C => p ≤ span C)

private theorem interior_factor_multiplicity {D X : Diagram} (hD : IsConnectedSkew D)
    (hX : IsConnectedSkew X) :
    emultiplicity (cellSchur X) (CornerGluing.cellSchur (CornerGluing.diagramInterior D)
      (CornerGluing.IsSkew.interior hD.1)) =
    ((CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).filter
      (fun C => cellSchur C = cellSchur X)).card := by
  classical
  let f := CornerGluing.cellSchur X hX.1
  have hf : Irreducible f := CornerGluing.irreducible_cellSchur hX
  rw [← SkewRestorationTensor.cellSchur_eq_skew X hX.1]
  let I := CornerGluing.diagramInterior D
  let hI : CornerGluing.IsSkew I := CornerGluing.IsSkew.interior hD.1
  let s := CornerGluing.edgeComponents I
  change emultiplicity f _ = ((s.filter (fun C => cellSchur C = f)).card : ℕ∞)
  rw [CornerGluing.cellSchur, Finset.emultiplicity_prod hf.prime]
  have hsum : (∑ C ∈ s.attach,
      emultiplicity f (CornerGluing.connectedSchur C.1
        (CornerGluing.isConnectedSkew_component hI C.2))) =
      ∑ C ∈ s, if cellSchur C = f then (1 : ℕ∞) else 0 := by
    rw [← Finset.sum_attach s (fun C => if cellSchur C = f then (1 : ℕ∞) else 0)]
    apply Finset.sum_congr rfl
    intro C _
    have hC := CornerGluing.isConnectedSkew_component hI C.2
    rw [← CornerGluing.cellSchur_eq_connected hC]
    have he := SkewRestorationTensor.cellSchur_eq_skew C.1 hC.1
    rw [← he]
    by_cases hh : CornerGluing.cellSchur C.1 hC.1 = f
    · rw [ite_eq_left hh, hh]
      simpa only [pow_one, Nat.cast_one] using emultiplicity_pow_self_of_prime hf.prime 1
    · rw [ite_eq_right hh, emultiplicity_eq_zero]
      intro hd
      exact hh ((CornerGluing.cellSchur_eq_of_associated hX.1 hC.1
        (hf.associated_of_dvd (CornerGluing.irreducible_cellSchur hC) hd)).symm)
  rw [hsum, ← Finset.sum_filter]
  simp

private theorem span_of_component_function {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    SkewCornerDescent.Matrix.polynomialSpan (cellSchur C) = span C := by
  have hCc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hC
  exact (congrArg SkewCornerDescent.Matrix.polynomialSpan
    (SkewRestorationTensor.cellSchur_eq_skew C hCc.1).symm).trans
    (CornerGluing.polynomialSpan_cellSchur hCc)

/-- Equal parent functions give equal inventories of actual large components, including
repeated occurrences of the same connected Schur function. -/
theorem large_component_functions_eq {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (he : cellSchur D = cellSchur E) (p : ℕ) :
    (largeComponents p D).val.map cellSchur = (largeComponents p E).val.map cellSchur := by
  classical
  have hI := CornerGluing.interiorSchur_eq_of_cellSchur_eq hD hE (by
    simpa only [SkewRestorationTensor.cellSchur_eq_skew] using he)
  apply Multiset.ext.mpr
  intro f
  simp only [Multiset.count_map, eq_comm (a := f), ← Finset.filter_val]
  change ((largeComponents p D).filter (fun C => cellSchur C = f)).card =
    ((largeComponents p E).filter (fun C => cellSchur C = f)).card
  by_cases hf : ∃ X : Diagram, IsConnectedSkew X ∧ cellSchur X = f ∧ p ≤ span X
  · obtain ⟨X, hX, rfl, hpX⟩ := hf
    have hfilter (B : Diagram) (hB : IsConnectedSkew B) :
        (largeComponents p B).filter (fun C => cellSchur C = cellSchur X) =
          (CornerGluing.edgeComponents (CornerGluing.diagramInterior B)).filter
            (fun C => cellSchur C = cellSchur X) := by
      ext C
      simp only [largeComponents, Finset.mem_filter, and_assoc]
      refine and_congr_right (fun hC => ⟨And.right, fun h => ⟨?_, h⟩⟩)
      rw [← span_of_component_function hB hC, h]
      rw [← SkewRestorationTensor.cellSchur_eq_skew X hX.1, CornerGluing.polynomialSpan_cellSchur hX]
      exact hpX
    rw [hfilter D hD, hfilter E hE]
    exact Nat.cast_injective (R := ℕ∞)
      ((interior_factor_multiplicity hD hX).symm.trans
        ((congrArg (emultiplicity (cellSchur X)) hI).trans (interior_factor_multiplicity hE hX)))
  · have hfilter (B : Diagram) (hB : IsConnectedSkew B) :
        (largeComponents p B).filter (fun C => cellSchur C = f) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C h
      simp only [largeComponents, Finset.mem_filter] at h
      have hCc := CornerGluing.isConnectedSkew_component
        (CornerGluing.IsSkew.interior hB.1) h.1.1
      exact hf ⟨C, hCc, h.2, h.1.2⟩
    rw [hfilter D hD, hfilter E hE]

section ComposeWords

variable {ω : MarkedInner} {s t : ℤ}

private theorem native_bits_lowerH (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hH : ω.LowerH) :
    ω.lo (ω.widthZ - 1) - ω.lo ω.widthZ = 0 ∧
      (s < ω.widthZ → ω.hi (ω.widthZ - 1) - ω.hi ω.widthZ = 1) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.lower_caps_H hH
  obtain ⟨-, -, -, -, hS, -⟩ := hph
  have bB := h.bit_hi' (a := ω.widthZ - 1) (b := ω.widthZ) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun hs => ?_⟩
  have hT := (hS (ω.widthZ - 1) (by omega) (by omega)).mpr (by omega)
  unfold MarkedInner.TailLower at hT
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hT
  omega

private theorem native_bits_lowerV (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hV : ω.LowerV) :
    ω.hi (ω.widthZ - 1) - ω.hi ω.widthZ = 1 ∧
      (s < ω.widthZ → ω.lo (ω.widthZ - 1) - ω.lo ω.widthZ = 0) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.lower_caps_V hV
  obtain ⟨-, -, -, -, hS, -⟩ := hph
  have bA := h.bit_lo' (a := ω.widthZ - 1) (b := ω.widthZ) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun hs => ?_⟩
  have hT := (hS (ω.widthZ - 1) (by omega) (by omega)).mpr (by omega)
  unfold MarkedInner.TailLower at hT
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hT
  omega

private theorem native_bits_upperH (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hH : ω.UpperH) :
    ω.hi (ω.period - 1) - ω.hi ω.period = 0 ∧
      (0 < t → ω.lo (ω.period - 1) - ω.lo ω.period = 1) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.upper_caps_H hH
  obtain ⟨-, -, -, -, -, hT⟩ := hph
  have bA := h.bit_lo' (a := ω.period - 1) (b := ω.period) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun ht => ?_⟩
  have hU := (hT 0 (le_refl _) (by omega)).mpr ht
  unfold MarkedInner.TailUpper at hU
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hU
  omega

private theorem native_bits_upperV (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hV : ω.UpperV) :
    ω.lo (ω.period - 1) - ω.lo ω.period = 1 ∧
      (0 < t → ω.hi (ω.period - 1) - ω.hi ω.period = 0) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.upper_caps_V hV
  obtain ⟨-, -, -, -, -, hT⟩ := hph
  have bB := h.bit_hi' (a := ω.period - 1) (b := ω.period) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun ht => ?_⟩
  have hU := (hT 0 (le_refl _) (by omega)).mpr ht
  unfold MarkedInner.TailUpper at hU
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hU
  omega

private theorem native_end_bits (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) :
    ((0 : ℤ) ∉ holesB ω.case s t → Xw ω.E ω.period = 0) ∧
    ((0 : ℤ) ∉ holesA ω.case s t → Yw ω.E ω.period = 1) ∧
    (ω.widthZ ∉ holesB ω.case s t → Xw ω.E ω.widthZ = 1) ∧
    (ω.widthZ ∉ holesA ω.case s t → Yw ω.E ω.widthZ = 0) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hspE : (span ω.E : ℤ) = ω.period + ω.widthZ := h.1.1.span_eq
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hx {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span ω.E : ℤ)) :
      Xw ω.E k = ω.hi (k - 1) - ω.hi k := by
    rw [Xw_of_mem h1 h2]
    unfold wordB bitB MarkedInner.hi
    rw [show minContent ω.E + k - 1 = minContent ω.E + (k - 1) by ring]
  have hy {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span ω.E : ℤ)) :
      Yw ω.E k = ω.lo (k - 1) - ω.lo k := by
    rw [Yw_of_mem h1 h2]
    unfold wordA bitA MarkedInner.lo
    rw [show minContent ω.E + k - 1 = minContent ω.E + (k - 1) by ring]
  rw [hx (by omega) (by omega), hy (by omega) (by omega), hx (by omega) (by omega),
    hy (by omega) (by omega)]
  have hat := h.attach
  cases hc : ω.case
  · obtain ⟨hl, hu⟩ := hat.1 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerH h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperH h hph hu
    simp only [holesA, holesB, Finset.mem_singleton]
    refine ⟨fun _ => u1, fun h0 => u2 (by omega), fun h0 => l2 (by omega), fun _ => l1⟩
  · obtain ⟨hl, hu⟩ := hat.2.1 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerV h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperV h hph hu
    simp only [holesA, holesB, Finset.mem_singleton]
    refine ⟨fun h0 => u2 (by omega), fun _ => u1, fun _ => l1, fun h0 => l2 (by omega)⟩
  · obtain ⟨hl, hu⟩ := hat.2.2.1 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerH h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperV h hph hu
    simp only [holesA, holesB, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
    refine ⟨fun h0 => u2 (by omega), fun _ => u1, fun h0 => l2 (by omega), fun _ => l1⟩
  · obtain ⟨hl, hu⟩ := hat.2.2.2 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerV h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperH h hph hu
    simp only [holesA, holesB, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
    refine ⟨fun _ => u1, fun h0 => u2 (by omega), fun _ => l1, fun h0 => l2 (by omega)⟩

private theorem word_class_const (W : ℤ → ℤ) {f N : ℤ} {S : Finset ℤ} (hf : 0 < f)
    (hper : ∀ x, 1 ≤ x → x + f ≤ N - 1 → x % f ∉ S → W x = W (x + f))
    (h0 : (0 : ℤ) ∉ S → W 0 = W f)
    (hN : N % f ∉ S → W N = W (if N % f = 0 then f else N % f))
    {k : ℤ} (hk0 : 0 ≤ k) (hkN : k ≤ N) (hS : k % f ∉ S) :
    W k = W (if k % f = 0 then f else k % f) := by
  by_cases hkz : k = 0
  · subst k
    simpa using h0 hS
  by_cases hkn : k = N
  · subst k
    exact hN hS
  let r := if k % f = 0 then f else k % f
  have hr0 := Int.emod_nonneg k hf.ne'
  have hr1 : 0 < r := by dsimp [r]; split_ifs <;> omega
  have hrf : r ≤ f := by
    have := Int.emod_lt_of_pos k hf
    dsimp [r]; split_ifs <;> omega
  have hdiv := Int.mul_ediv_add_emod k f
  have hrk : r ≤ k := by
    have hkn := Int.ediv_nonneg (show 0 ≤ k - 1 by omega) hf.le
    have := Int.mul_ediv_add_emod (k - 1) f
    dsimp [r]
    split_ifs with hz
    · have hq : 0 < k / f := by contrapose! hkz; nlinarith
      nlinarith
    · have hq := Int.ediv_nonneg hk0 hf.le
      nlinarith
  have hrmod : r % f = k % f := by
    dsimp [r]
    split_ifs with hz
    · simp [hz]
    · exact Int.emod_emod _ _
  obtain ⟨q, hq⟩ : f ∣ k - r := Int.dvd_iff_emod_eq_zero.mpr (by
    rw [Int.sub_emod, hrmod, sub_self, Int.zero_emod])
  have hq0 : 0 ≤ q := by nlinarith
  have hqZ : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
  have he : r + (q.toNat : ℤ) * f = k := by rw [hqZ]; nlinarith
  have h := chain_up W hf.le hper q.toNat r (by omega) (by rwa [hrmod]) (by rw [he]; omega)
  rwa [he] at h

private theorem compose_fixed_words (hω : ω.IsLegal) (hph : ω.HasPhases s t)
    (hf : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) (k : ℤ)
    (hk0 : 0 ≤ k) (hkN : k ≤ (span (ω.compose D) : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t →
      Xw (ω.compose D) k = Xw ω.E (if k % ω.period = 0 then ω.period else k % ω.period)) ∧
    (k % ω.period ∉ holesA ω.case s t →
      Yw (ω.compose D) k = Yw ω.E (if k % ω.period = 0 then ω.period else k % ω.period)) := by
  let f := ω.period
  let N := (span (ω.compose D) : ℤ)
  let w := ω.widthZ
  let n := (span D : ℤ)
  let r := if k % f = 0 then f else k % f
  have hf0 : 0 < f := by omega
  have hw0 : 0 ≤ w := hω.2.2.1.1
  have hwf : w < f := hω.2.2.1.2
  have hn : 1 ≤ n := SkewGluing.span_pos hD
  have hN : N = n * f + w := MarkedInner.span_compose hD hω
  have hfN : f ≤ N := by nlinarith
  have hN0 : 1 ≤ N := by omega
  have hNmod : N % f = w := by
    rw [hN, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hw0 hwf]
  have hCc := hω.isConnectedSkew_compose hD
  have hL : (((span (ω.compose D) - 1 : ℕ)) : ℤ) = N - 1 := by omega
  obtain ⟨pA, pB⟩ := hω.periodExcept_both hph hD
  have hp : (ω.period.toNat : ℤ) = f := Int.toNat_of_nonneg hf0.le
  unfold PeriodWords.PeriodExcept at pA pB
  rw [hp] at pA pB
  have perX (x : ℤ) (h1 : 1 ≤ x) (h2 : x + f ≤ N - 1)
      (h3 : x % f ∉ holesB ω.case s t) : Xw (ω.compose D) x = Xw (ω.compose D) (x + f) := by
    rw [Xw_of_mem h1 (by omega), Xw_of_mem (by omega) (by omega)]
    exact pB x (by rw [Finset.mem_Icc, hL]; omega) h3
  have perY (x : ℤ) (h1 : 1 ≤ x) (h2 : x + f ≤ N - 1)
      (h3 : x % f ∉ holesA ω.case s t) : Yw (ω.compose D) x = Yw (ω.compose D) (x + f) := by
    rw [Yw_of_mem h1 (by omega), Yw_of_mem (by omega) (by omega)]
    exact pA x (by rw [Finset.mem_Icc, hL]; omega) h3
  have rpos : 0 < r := by
    have := Int.emod_nonneg k hf0.ne'
    dsimp [r]; split_ifs <;> omega
  have rle : r ≤ f := by
    have := Int.emod_lt_of_pos k hf0
    dsimp [r]; split_ifs <;> omega
  have rmod : r % f = k % f := by
    dsimp [r]; split_ifs with h
    · simp [h]
    · exact Int.emod_emod _ _
  have hnpos {z : ℤ} (hz : 0 < z) (hzf : z ≤ f) : natPos f n z = z := by
    have hd : (z - 1) / f = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [natPos, show ¬ z ≤ 0 by omega, hd, min_eq_left (by omega : (0 : ℤ) ≤ n - 1)]
  have native (z : ℤ) (hz : 0 < z) (hzf : z ≤ f) :=
    hω.compose_native hph hf hD z hz.le (hzf.trans hfN)
  have at_r := native r rpos rle
  rw [hnpos rpos rle, rmod] at at_r
  have finish (W : ℤ → ℤ) (F : ℤ → ℤ) (S : Finset ℤ)
      (per : ∀ x, 1 ≤ x → x + f ≤ N - 1 → x % f ∉ S → W x = W (x + f))
      (hrW : k % f ∉ S → W r = F r)
      (h0 : (0 : ℤ) ∉ S → W 0 = W f)
      (hN : N % f ∉ S → W N = W (if N % f = 0 then f else N % f))
      (hs : k % f ∉ S) : W k = F r :=
    (word_class_const W hf0 per h0 hN hk0 hkN hs).trans (hrW hs)
  change (k % f ∉ holesB ω.case s t → Xw (ω.compose D) k = Xw ω.E r) ∧
    (k % f ∉ holesA ω.case s t → Yw (ω.compose D) k = Yw ω.E r)
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hphn⟩
  · have he : ω.IsLegalEmpty := ⟨hω, hW⟩
    have hw : w = 0 := he.width_zero
    have hNf : N % f = 0 := hNmod.trans hw
    have hb : (0 : ℤ) ∈ holesB ω.case 0 0 := by simp [holesB, he.case_a]
    have ha : (0 : ℤ) ∈ holesA ω.case 0 0 := by simp [holesA, he.case_a]
    exact ⟨finish _ _ _ perX at_r.1 (fun h => (h hb).elim)
      (fun h => (h (hNf.symm ▸ hb)).elim),
      finish _ _ _ perY at_r.2 (fun h => (h ha).elim) (fun h => (h (hNf.symm ▸ ha)).elim)⟩
  · have hne : ω.IsLegalNonempty := ⟨hω, hW⟩
    obtain ⟨fX, fY, wX, wY⟩ := native_end_bits hne hphn
    have hw : 0 < w := hne.width_pos
    have wmod : w % f = w := Int.emod_eq_of_lt hw.le hwf
    have at_f := native f hf0 le_rfl
    have at_w := native w hw hwf.le
    rw [hnpos hf0 le_rfl, Int.emod_self] at at_f
    rw [hnpos hw hwf.le, wmod] at at_w
    constructor
    · apply finish _ _ _ perX at_r.1
      · intro h
        rw [Xw_zero, at_f.1 h, fX h]
      · rw [hNmod]
        intro h
        rw [ite_eq_right hw.ne', at_w.1 h, wX h]
        exact Xw_span (SkewGluing.span_pos hCc)
    · apply finish _ _ _ perY at_r.2
      · intro h
        rw [Yw_zero, at_f.2 h, fY h]
      · rw [hNmod]
        intro h
        rw [ite_eq_right hw.ne', at_w.2 h, wY h]
        exact Yw_span (SkewGluing.span_pos hCc)

private theorem compose_span_nat (hω : ω.IsLegal) {p : ℕ} (hp : ω.period = p)
    {D : Diagram} (hD : IsConnectedSkew D) : span (ω.compose D) = span D * p + ω.width := by
  have h := MarkedInner.span_compose hD hω
  rw [hp] at h
  exact_mod_cast h

private theorem compose_words_on_window (hω : ω.IsLegal) {p : ℕ} (hp : ω.period = p)
    (hf : 2 ≤ ω.period) {D C : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    {a : ℕ} (ha : a + span C ≤ span D)
    (hwords : ∀ j ≤ span C, wordX D (a + j) = wordX C j ∧ wordY D (a + j) = wordY C j)
    {k : ℕ} (hk : k ≤ span (ω.compose C)) :
    wordX (ω.compose D) (a * p + k) = wordX (ω.compose C) k ∧
      wordY (ω.compose D) (a * p + k) = wordY (ω.compose C) k := by
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    change (ω.width : ℤ) < ω.period at this
    omega
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  have hDF := hω.isConnectedSkew_compose hD
  have hCF := hω.isConnectedSkew_compose hC
  have hspanD := compose_span_nat hω hp hD
  have hspanC := compose_span_nat hω hp hC
  let j := k / p
  let r := k % p
  have hr : r < p := Nat.mod_lt _ hp0
  have hkr : k = j * p + r := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod k p).symm
  have hj : j ≤ span C := by
    by_contra! h
    have := Nat.mul_le_mul_right p (show span C + 1 ≤ j by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hDj : a + j ≤ span D := by omega
  have hkD : a * p + k ≤ span (ω.compose D) := by
    have := Nat.mul_le_mul_right p ha
    rw [Nat.add_mul] at this
    omega
  have hkCZ : (k : ℤ) = (j : ℤ) * ω.period + (r : ℤ) := by rw [hp]; exact_mod_cast hkr
  have hkDZ : ((a * p + k : ℕ) : ℤ) = ((a + j : ℕ) : ℤ) * ω.period + (r : ℤ) := by
    rw [hp]
    push_cast
    rw [hp] at hkCZ
    rw [hkCZ]
    ring
  have hmod1 : (k : ℤ) % ω.period = (r : ℤ) := by
    rw [hkCZ, Int.add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by positivity) (by omega)]
  have hmod2 : ((a * p + k : ℕ) : ℤ) % ω.period = (r : ℤ) := by
    rw [hkDZ, Int.add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by positivity) (by omega)]
  have hd := compose_fixed_words hω hph hf hD (a * p + k : ℕ) (by positivity)
    (by exact_mod_cast hkD)
  have hc := compose_fixed_words hω hph hf hC k (by positivity) (by exact_mod_cast hk)
  rw [hmod2] at hd
  rw [hmod1] at hc
  have d := hω.compose_ports hph hD (a + j : ℕ) (by positivity) (by exact_mod_cast hDj)
  have c := hω.compose_ports hph hC j (by positivity) (by exact_mod_cast hj)
  rw [Xw_eq_wordX hD hDj, Yw_eq_wordY hD hDj, (hwords j hj).1, (hwords j hj).2] at d
  rw [Xw_eq_wordX hC hj, Yw_eq_wordY hC hj] at c
  have he := d.trans c.symm
  refine ⟨?_, ?_⟩
  · rw [← Xw_eq_wordX hDF hkD, ← Xw_eq_wordX hCF hk]
    by_cases hm : (r : ℤ) ∈ holesB ω.case s t
    · rw [hkDZ, hkCZ]
      cases hcase : ω.case
      all_goals simp only [hcase, holesB, portDecode, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, Prod.mk.injEq] at hm he
      case a => rw [hm]; exact he.1
      case b => rw [hm]; omega
      case c =>
        rcases hm with hm | hm
        · rw [hm]; omega
        · rw [hm]; exact he.1
    · exact (hd.1 hm).trans (hc.1 hm).symm
  · rw [← Yw_eq_wordY hDF hkD, ← Yw_eq_wordY hCF hk]
    by_cases hm : (r : ℤ) ∈ holesA ω.case s t
    · rw [hkDZ, hkCZ]
      cases hcase : ω.case
      all_goals simp only [hcase, holesA, portDecode, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, Prod.mk.injEq] at hm he
      case a => rw [hm]; exact he.2
      case b => rw [hm]; omega
      case d =>
        rcases hm with hm | hm
        · rw [hm]; exact he.2
        · rw [hm]; omega
    · exact (hd.2 hm).trans (hc.2 hm).symm

private theorem compose_height_samples (hω : ω.IsLegal) {p : ℕ} (hp : ω.period = p)
    (hf : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {j : ℕ} (hj : j < span D) :
    heightB (ω.compose D) (j * p + ω.width) = heightB D j ∧
      heightB (ω.compose D) ((j + 1) * p - 1) = heightB D j := by
  have hn := hω.hwd_compose_private hf hD (j := (j : ℤ)) (by positivity) (by exact_mod_cast hj)
  have hF := hω.isConnectedSkew_compose hD
  have hs := compose_span_nat hω hp hD
  have hp0 : 0 < p := by omega
  have hprod := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hprod
  have h1 : j * p + ω.width ≤ span (ω.compose D) := by omega
  have h2 : (j + 1) * p - 1 ≤ span (ω.compose D) := by
    rw [Nat.add_mul, one_mul]
    omega
  have e1 : (j : ℤ) * ω.period + ω.widthZ = ((j * p + ω.width : ℕ) : ℤ) := by
    rw [hp]; rfl
  have e2 : (j : ℤ) * ω.period + ω.period - 1 = (((j + 1) * p - 1 : ℕ) : ℤ) := by
    rw [hp, Nat.cast_sub (Nat.succ_le_of_lt (Nat.mul_pos (by omega) hp0))]
    push_cast
    ring
  rw [e1, e2, hwd_eq_heightB hF h1, hwd_eq_heightB hF h2, hwd_eq_heightB hD hj.le] at hn
  exact hn

private theorem composed_child_positive_interval (hω : ω.IsLegal) {p : ℕ} (hp : ω.period = p)
    (hf : 2 ≤ ω.period) {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    let a := componentStart D C
    PositiveInterval (ω.compose D) (a * p) ((a + span C) * p + ω.width) := by
  let a := componentStart D C
  let l := span C
  let A := a * p
  let L := l * p + ω.width
  have h : PositiveInterval D a (a + l) := component_positive_interval hD hC
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hD.1) hC
  have hQ := hω.isConnectedSkew_compose hCc
  have hspan : span (ω.compose C) = L := compose_span_nat hω hp hCc
  have hp0 : 0 < p := by omega
  have ha : 0 < a := h.start_pos
  have hAl : 0 < A := Nat.mul_pos ha hp0
  have hl : 0 < l := SkewRestorationClock.Words.span_pos hCc
  have hL : 0 < L := Nat.add_pos_left (Nat.mul_pos hl hp0) _
  have hb : a + l < span D := h.end_lt_span
  have hbefore := (compose_height_samples hω hp hf hD (j := a - 1) (by omega)).2
  have ha1 : a - 1 + 1 = a := by omega
  rw [ha1, h.before] at hbefore
  have hafter := (compose_height_samples hω hp hf hD hb).1.trans h.after
  have hspanD := compose_span_nat hω hp hD
  have hb' := Nat.mul_lt_mul_of_pos_right hb hp0
  have hsum (j : ℕ) (hj : j ≤ L) :
      heightB (ω.compose D) (A + j) = heightB (ω.compose C) j + 1 := by
    have hs := sum_window (wordX (ω.compose D)) (wordY (ω.compose D)) (A - 1) (j + 1)
    rw [show A - 1 + 1 = A by omega, show A - 1 + (j + 1) = A + j by omega] at hs
    change (∑ i ∈ Finset.range (j + 1),
      (wordY (ω.compose D) (A + i) - wordX (ω.compose D) (A + i))) =
      heightB (ω.compose D) (A + j) - heightB (ω.compose D) (A - 1) at hs
    have he : (∑ i ∈ Finset.range (j + 1),
        (wordY (ω.compose D) (A + i) - wordX (ω.compose D) (A + i))) =
        heightB (ω.compose C) j := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨hx, hy⟩ := compose_words_on_window hω hp hf hD hCc hb.le
        (fun j hj => ⟨(component_words hD hC hj).1.symm, (component_words hD hC hj).2.symm⟩)
        (k := i) (by omega)
      change wordY (ω.compose D) (A + i) - wordX (ω.compose D) (A + i) = _
      rw [hx, hy]
    change heightB (ω.compose D) (A - 1) = 1 at hbefore
    omega
  have he : (a + span C) * p + ω.width = A + L := by dsimp [A, L, l]; ring
  change PositiveInterval (ω.compose D) A ((a + span C) * p + ω.width)
  rw [he]
  refine ⟨hAl, by omega, ?_, hbefore, ?_, ?_⟩
  · rw [← he, hspanD]
    exact Nat.add_lt_add_right hb' _
  · rw [← he]
    exact hafter
  · intro k hk1 hk2
    have h := hsum (k - A) (by omega)
    rw [Nat.add_sub_of_le hk1] at h
    have hh := (closedWord_wordX_wordY hQ).height_pos (k - A) (by omega)
    change 0 < heightB (ω.compose C) (k - A) at hh
    omega

private theorem translate_of_component_words {D C B : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D))
    (hB : IsConnectedSkew B) (hs : span C = span B)
    (hw : ∀ j ≤ span C, wordX C j = wordX B j ∧ wordY C j = wordY B j) :
    ∃ v, C = translate v B := by
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hD.1) hC
  apply eq_translate_of_bits hB hCc hs.symm
  · intro j hj hjs
    have he := (hw j (by omega)).2
    rwa [wordY_internal hj (by omega), wordY_internal hj hjs, eq_comm] at he
  · intro j hj hjs
    have he := (hw j (by omega)).1
    rwa [wordX_internal hj (by omega), wordX_internal hj hjs, eq_comm] at he

/-- A composed southeast child is a literal component of the source proper square.
Its opening is the dilated coarse opening, and the closing includes the marked width. -/
theorem composed_child_component (hω : ω.IsLegal) {p : ℕ} (hp : ω.period = p)
    (hf : 2 ≤ ω.period) {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    ∃ B ∈ largeComponents p (ω.compose D),
      componentStart (ω.compose D) B = componentStart D C * p ∧
      span B = span C * p + ω.width ∧ ∃ v, B = translate v (ω.compose C) := by
  classical
  let a := componentStart D C
  have hl : PositiveInterval (ω.compose D) (a * p) ((a + span C) * p + ω.width) :=
    composed_child_positive_interval hω hp hf hD hC
  have hF := hω.isConnectedSkew_compose hD
  obtain ⟨B, ⟨hB, hstart, hclose⟩, _⟩ := (positive_interval_iff_component hF).mp hl
  have hBspan : span B = span C * p + ω.width := by
    rw [Nat.add_mul, ← hstart] at hclose
    omega
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hD.1) hC
  have hQ := hω.isConnectedSkew_compose hCc
  have hsp := compose_span_nat hω hp hCc
  have hlarge : p ≤ span B := by
    rw [hBspan]
    exact (Nat.le_mul_of_pos_left _ (SkewRestorationClock.Words.span_pos hCc)).trans
      (Nat.le_add_right _ _)
  refine ⟨B, Finset.mem_filter.mpr ⟨hB, hlarge⟩, hstart, hBspan, ?_⟩
  apply translate_of_component_words hF hB hQ (hBspan.trans hsp.symm)
  intro j hj
  have hb := (component_positive_interval hD hC).end_lt_span
  have he := compose_words_on_window hω hp hf hD hCc hb.le
    (fun k hk => ⟨(component_words hD hC hk).1.symm, (component_words hD hC hk).2.symm⟩)
    (k := j) (by omega)
  have hm := component_words hF hB hj
  rw [hstart] at hm
  exact ⟨hm.1.trans he.1, hm.2.trans he.2⟩

private theorem sampled_index_in_large_interval {p w a b : ℕ} (hp : 0 < p) (hw : w < p)
    (hl : p ≤ b - a) : ∃ j, a ≤ j * p + w ∧ j * p + w < b := by
  let q := a / p
  let r := a % p
  have ha : a = q * p + r := by simpa only [Nat.mul_comm] using (Nat.div_add_mod a p).symm
  have hr : r < p := Nat.mod_lt _ hp
  by_cases h : r ≤ w
  · exact ⟨q, by omega, by omega⟩
  · refine ⟨q + 1, ?_, ?_⟩ <;> rw [Nat.add_mul, one_mul] <;> omega

/-- The large proper-square components of a chart source are exactly the literal
translated compositions of its southeast children, at their scaled openings. -/
theorem large_component_is_composed_child (hω : ω.IsLegal) {p : ℕ} (hp : ω.period = p)
    (hf : 2 ≤ ω.period) {D B : Diagram} (hD : IsConnectedSkew D)
    (hB : B ∈ largeComponents p (ω.compose D)) :
    ∃ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D),
      componentStart (ω.compose D) B = componentStart D C * p ∧
      span B = span C * p + ω.width ∧ ∃ v, B = translate v (ω.compose C) := by
  classical
  let F := ω.compose D
  let a := componentStart F B
  let b := a + span B
  have hF := hω.isConnectedSkew_compose hD
  obtain ⟨hB, hlarge⟩ := Finset.mem_filter.mp hB
  have h : PositiveInterval F a b := component_positive_interval hF hB
  have hp0 : 0 < p := by omega
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    change (ω.width : ℤ) < ω.period at this
    omega
  obtain ⟨j, hj1, hj2⟩ := sampled_index_in_large_interval hp0 hw (a := a) (b := b) (by omega)
  have hspan : span F = span D * p + ω.width := compose_span_nat hω hp hD
  have hb := h.end_lt_span
  have hj : j < span D := by
    by_contra! hno
    have hh := Nat.mul_le_mul_right p hno
    omega
  have hh := (compose_height_samples hω hp hf hD hj).1
  have hm := h.inside _ hj1 hj2
  change 1 < heightB F (j * p + ω.width) at hm
  rw [hh] at hm
  obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp ((interior_content_iff_height hD hj).mpr hm)
  have hmC : x ∈ (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).biUnion id := by
    rw [CornerGluing.biUnion_edgeComponents]; exact hx
  obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hmC
  change x ∈ C at hxC
  let c := componentStart D C
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hD.1) hC
  have hEnds := component_content_endpoints hD hC
  have hspC := span_eq_of_isConnectedSkew hCc
  have hlow := minContent_le (content_mem_contents hxC)
  have hhigh := le_maxContent (content_mem_contents hxC)
  have hcj : c ≤ j := by dsimp [c, componentStart]; omega
  have hjc : j < c + span C := by dsimp [c, componentStart]; omega
  obtain ⟨B', hB', hstart, hspan', htrans⟩ := composed_child_component hω hp hf hD hC
  have hB'm := (Finset.mem_filter.mp hB').1
  have h' := component_positive_interval hF hB'm
  change componentStart F B' = c * p at hstart
  rw [hstart, hspan', ← Nat.add_assoc, ← Nat.add_mul] at h'
  have hs1 := Nat.mul_le_mul_right p hcj
  have hs2 := Nat.mul_lt_mul_of_pos_right hjc hp0
  have hstart' : a = c * p := by
    rcases le_total a (c * p) with hh' | hh'
    · exact (positive_interval_eq h h' hh' (by omega)).1
    · exact (positive_interval_eq h' h hh' (by omega)).1.symm
  have he : B = B' := component_eq_of_start hF hB hB'm (hstart'.trans hstart.symm)
  subst B'
  exact ⟨C, hC, hstart, hspan', htrans⟩

end ComposeWords

/-- A literal component uses at most the parent's area minus its content span. -/
theorem component_area_le {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    C.card ≤ D.card - span D := by
  have ha := Plan.card_eq_span_add_countSE hD.1
  have hc := Finset.card_le_card (CornerGluing.component_subset hC)
  change D.card = span D + (CornerGluing.diagramInterior D).card at ha
  omega

/-- Literal components in the proper square are strictly smaller than their parent. -/
theorem component_area_lt {D C : Diagram} (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    C.card < D.card := by
  have hb := component_area_le hD hC
  have hspan := SkewRestorationClock.Words.span_pos hD
  have hs : span D ≤ D.card := Finset.card_image_le
  omega

/-- The nonempty large inventory is equivalent to a nonempty southeast interior of the outer. -/
theorem large_components_nonempty_iff {ω : MarkedInner} (hω : ω.IsLegal) {p : ℕ}
    (hp : ω.period = p) (hf : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) :
    (largeComponents p (ω.compose D)).Nonempty ↔ (CornerGluing.diagramInterior D).Nonempty := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨C, hC, -⟩ := large_component_is_composed_child hω hp hf hD hB
    obtain ⟨x, hx⟩ := (CornerGluing.isEdgeConnected_component hC).1
    exact ⟨x, CornerGluing.component_subset hC hx⟩
  · rintro ⟨x, hx⟩
    have hx' : x ∈ (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).biUnion id := by
      rw [CornerGluing.biUnion_edgeComponents]; exact hx
    obtain ⟨C, hC, _⟩ := Finset.mem_biUnion.mp hx'
    obtain ⟨B, hB, -⟩ := composed_child_component hω hp hf hD hC
    exact ⟨B, hB⟩

/-- A legal composite has a large proper component exactly when its outer is not a ribbon. -/
theorem large_components_nonempty_iff_not_ribbon {ω : MarkedInner} (hω : ω.IsLegal)
    {p : ℕ} (hp : ω.period = p) (hf : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) :
    (largeComponents p (ω.compose D)).Nonempty ↔ ¬ Plan.IsRibbon D := by
  rw [large_components_nonempty_iff hω hp hf hD, ← Finset.card_pos]
  have h := Plan.card_eq_span_add_countSE hD.1
  change D.card = span D + (CornerGluing.diagramInterior D).card at h
  change 0 < (CornerGluing.diagramInterior D).card ↔ ¬ (IsConnectedSkew D ∧ D.card = span D)
  constructor
  · intro hc hh
    have := hh.2
    omega
  · intro hh
    by_contra! hzero
    exact hh ⟨hD, by omega⟩

/-- Translating the parent and its component does not change the opening seat. -/
theorem componentStart_translate {D C : Diagram} (hD : D.Nonempty) (hC : C.Nonempty)
    (v : ℤ × ℤ) : componentStart (translate v D) (translate v C) = componentStart D C := by
  simp only [componentStart, minContent_translate hD, minContent_translate hC,
    add_sub_add_right_eq_sub]

/-- The occurrence inventory is transported literally under translation. -/
theorem largeComponents_translate (p : ℕ) (D : Diagram) (v : ℤ × ℤ) :
    largeComponents p (translate v D) = (largeComponents p D).image (SkewGluing.translate v) := by
  classical
  change largeComponents p (CornerGluing.translate v D) = _
  have hs (B : Diagram) : span (CornerGluing.translate v B) = span B :=
    SkewGluing.span_translate v
  unfold largeComponents
  rw [CornerGluing.interior_translate, CornerGluing.edgeComponents_translate]
  ext C
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hp⟩
    exact ⟨B, ⟨hB, (hs B) ▸ hp⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hp⟩, rfl⟩
    exact ⟨⟨B, hB, rfl⟩, (hs B).symm ▸ hp⟩

private theorem proper_chart_period_two_le {χ : Chart} (hχ : χ.IsProperLegal) : 2 ≤ χ.ω.period := by
  have hω := hχ.2.2.2
  have he := hω.1.span_eq
  have he2 := CornerGluing.two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
  have hn := hω.2.2.1.2
  change (χ.ω.width : ℤ) < χ.ω.period at hn
  change (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width at he
  change 2 ≤ span χ.ω.E at he2
  omega

/-- The chart description holds on the specified source, not just its untranslated representative.
Noncell children inherit a proper chart, without making any claim about the mate's mark. -/
theorem chart_large_component {χ : Chart} {F B : Diagram} {p : ℕ}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hp : χ.period = p)
    (hB : B ∈ largeComponents p F) :
    ∃ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D),
      1 ≤ span C ∧ span C + 2 ≤ span χ.D ∧
      componentStart F B = componentStart χ.D C * p ∧
      span B = span C * p + χ.ω.width ∧ B.card ≤ F.card - span F ∧ B.card < F.card ∧
      (⟨C, χ.ω⟩ : Chart).IsChartOf B ∧
      (2 ≤ span C → (⟨C, χ.ω⟩ : Chart).IsProperLegal) := by
  classical
  obtain ⟨v, rfl⟩ := hF
  rw [largeComponents_translate] at hB
  obtain ⟨B₀, hB₀, ht⟩ := Finset.mem_image.mp hB
  subst B
  obtain ⟨C, hC, hstart, hspan, u, hu⟩ :=
    large_component_is_composed_child hχ.2.2.2 hp (proper_chart_period_two_le hχ) hχ.1 hB₀
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hχ.1.1) hC
  have hP := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hBc := (Finset.mem_filter.mp hB₀).1
  have hBt : CornerGluing.translate v B₀ ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior (CornerGluing.translate v χ.parent)) := by
    rw [CornerGluing.interior_translate, CornerGluing.edgeComponents_translate]
    exact Finset.mem_image_of_mem _ hBc
  have hPt := isConnectedSkew_translate v hP
  have ha := component_positive_interval hχ.1 hC
  have ha1 := ha.start_pos
  have ha2 := ha.end_lt_span
  refine ⟨C, hC, SkewRestorationClock.Words.span_pos hCc, by omega, ?_, ?_,
    component_area_le hPt hBt, component_area_lt hPt hBt, ?_, ?_⟩
  · exact (componentStart_translate (D := χ.parent) hP.2.1
      (CornerGluing.isEdgeConnected_component hBc).1 v).trans hstart
  · rw [SkewGluing.span_translate, hspan]
  · exact ⟨v + u, (congrArg (SkewGluing.translate v) hu).trans (SkewGluing.translate_translate v u)⟩
  · exact fun hl => ⟨hCc, hl.trans Finset.card_image_le, hχ.2.2.1, hχ.2.2.2⟩

/-- An actual large occurrence in the source has a literal connected occurrence on the
specified mate, with the same Schur function, span, and area. Multiplicities are supplied by
`large_component_functions_eq`. -/
theorem large_component_mate {D E B : Diagram} {p : ℕ} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (he : cellSchur D = cellSchur E)
    (hB : B ∈ largeComponents p D) :
    ∃ C ∈ largeComponents p E, cellSchur C = cellSchur B ∧
      span C = span B ∧ C.card = B.card := by
  classical
  have hm : cellSchur B ∈ (largeComponents p D).val.map cellSchur :=
    Multiset.mem_map.mpr ⟨B, hB, rfl⟩
  rw [large_component_functions_eq hD hE he p] at hm
  obtain ⟨C, hC, hEq⟩ := Multiset.mem_map.mp hm
  change C ∈ largeComponents p E at hC
  have hBc : IsConnectedSkew B := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hD.1) (Finset.mem_filter.mp hB).1
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hE.1) (Finset.mem_filter.mp hC).1
  exact ⟨C, hC, hEq, span_eq_of_cellSchur_eq hCc hBc hEq,
    Plan.card_eq_of_cellSchur_eq hCc hBc hEq⟩

/-- The geometric correspondence uses each coarse child and each literal large occurrence
exactly once, even when several children have the same Schur function. -/
theorem composed_children_equiv_large_components {ω : MarkedInner} (hω : ω.IsLegal)
    {p : ℕ} (hp : ω.period = p) (hf : 2 ≤ ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) :
    ∃ e : {C // C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)} ≃
        {B // B ∈ largeComponents p (ω.compose D)},
      ∀ C, componentStart (ω.compose D) (e C).1 = componentStart D C.1 * p ∧
        span (e C).1 = span C.1 * p + ω.width ∧
        ∃ v, (e C).1 = translate v (ω.compose C.1) := by
  classical
  let S := {C // C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)}
  let T := {B // B ∈ largeComponents p (ω.compose D)}
  have hF := hω.isConnectedSkew_compose hD
  have hp0 : 0 < p := by omega
  let e : S → T := fun C =>
    ⟨(composed_child_component hω hp hf hD C.2).choose,
      (composed_child_component hω hp hf hD C.2).choose_spec.1⟩
  have he (C : S) : componentStart (ω.compose D) (e C).1 = componentStart D C.1 * p ∧
      span (e C).1 = span C.1 * p + ω.width ∧ ∃ v, (e C).1 = translate v (ω.compose C.1) :=
    (composed_child_component hω hp hf hD C.2).choose_spec.2
  have hj : Function.Bijective e := by
    constructor
    · intro X Y hXY
      have h := congrArg (fun C : T => componentStart (ω.compose D) C.1) hXY
      rw [(he X).1, (he Y).1] at h
      apply Subtype.ext
      apply component_eq_of_start hD X.2 Y.2
      exact (Nat.mul_left_inj hp0.ne').mp h
    · intro Y
      obtain ⟨C, hC, hs, -, -⟩ := large_component_is_composed_child hω hp hf hD Y.2
      let X : S := ⟨C, hC⟩
      refine ⟨X, Subtype.ext (?_ : (e X).1 = Y.1)⟩
      exact component_eq_of_start hF (Finset.mem_filter.mp (e X).2).1
        (Finset.mem_filter.mp Y.2).1 ((he X).1.trans hs.symm)
  exact ⟨Equiv.ofBijective e hj, he⟩

/-- The composed child itself, before translation onto the proper board, satisfies the area
bound needed for induction. -/
theorem composed_child_area_le {ω : MarkedInner} (hω : ω.IsLegal)
    {p : ℕ} (hp : ω.period = p) (hf : 2 ≤ ω.period) {D C : Diagram}
    (hD : IsConnectedSkew D)
    (hC : C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    (ω.compose C).card ≤ (ω.compose D).card - span (ω.compose D) ∧
      (ω.compose C).card < (ω.compose D).card := by
  classical
  obtain ⟨B, hB, -, -, u, hu⟩ := composed_child_component hω hp hf hD hC
  have hF := hω.isConnectedSkew_compose hD
  have hm := (Finset.mem_filter.mp hB).1
  have hle := component_area_le hF hm
  have hlt := component_area_lt hF hm
  rw [hu, Plan.MarkFacts.card_translate] at hle hlt
  exact ⟨hle, hlt⟩

/-- There is a bijection between the actual large occurrences on Schur mates that preserves
their functions. No order of equal-function occurrences is imposed. -/
theorem large_component_mate_equiv {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (he : cellSchur D = cellSchur E) (p : ℕ) :
    ∃ e : {B // B ∈ largeComponents p D} ≃ {C // C ∈ largeComponents p E},
      ∀ B, cellSchur (e B).1 = cellSchur B.1 := by
  classical
  let φ (F : Diagram) (B : {B // B ∈ largeComponents p F}) := cellSchur B.1
  let fiber (F : Diagram) (f : Lambda) :
      {B // φ F B = f} ≃ ↥((largeComponents p F).filter (fun B => cellSchur B = f)) :=
    { toFun := fun B => ⟨B.1.1, Finset.mem_filter.mpr ⟨B.1.2, B.2⟩⟩
      invFun := fun B => ⟨⟨B.1, (Finset.mem_filter.mp B.2).1⟩, (Finset.mem_filter.mp B.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard (f : Lambda) :
      ((largeComponents p D).filter (fun B => cellSchur B = f)).card =
      ((largeComponents p E).filter (fun C => cellSchur C = f)).card := by
    have h := congrArg (Multiset.count f) (large_component_functions_eq hD hE he p)
    simp only [Multiset.count_map, eq_comm (a := f), ← Finset.filter_val] at h
    rw [Finset.card_def, Finset.card_def]
    exact h
  let e (f : Lambda) : {B // φ D B = f} ≃ {C // φ E C = f} :=
    (fiber D f).trans ((Finset.equivOfCardEq (hcard f)).trans (fiber E f).symm)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- The composed southeast children match the large occurrences of the specified Schur mate,
with multiplicity, their transported spans, and the strict area bound for induction. -/
theorem chart_children_match_mate {χ : Chart} {E : Diagram} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hE : IsConnectedSkew E)
    (he : cellSchur χ.parent = cellSchur E) :
    ∃ e : {C // C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D)} ≃
        {B // B ∈ largeComponents p E},
      ∀ C, cellSchur (e C).1 = cellSchur (χ.ω.compose C.1) ∧
        span (e C).1 = span C.1 * p + χ.ω.width ∧
        (e C).1.card = (χ.ω.compose C.1).card ∧ (e C).1.card < χ.parent.card := by
  classical
  have hω := hχ.2.2.2
  have hf := proper_chart_period_two_le hχ
  have hP : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hχ.1
  obtain ⟨e₁, h₁⟩ := composed_children_equiv_large_components hω hp hf hχ.1
  obtain ⟨e₂, h₂⟩ := large_component_mate_equiv hP hE he p
  refine ⟨e₁.trans e₂, fun C => ?_⟩
  obtain ⟨-, hspan, t, ht⟩ := h₁ C
  have hCs : IsConnectedSkew (χ.ω.compose C.1) :=
    hω.isConnectedSkew_compose (CornerGluing.isConnectedSkew_component
      (CornerGluing.IsSkew.interior hχ.1.1) C.2)
  have hC' : IsConnectedSkew (e₂ (e₁ C)).1 := CornerGluing.isConnectedSkew_component
    (CornerGluing.IsSkew.interior hE.1) (Finset.mem_filter.mp (e₂ (e₁ C)).2).1
  have hs := (h₂ (e₁ C)).trans (show cellSchur (e₁ C).1 = cellSchur (χ.ω.compose C.1) by
    rw [ht, cellSchur_translate])
  have hcard := Plan.card_eq_of_cellSchur_eq hC' hCs hs
  refine ⟨hs, ?_, hcard, ?_⟩
  · change span (e₂ (e₁ C)).1 = _
    rw [span_eq_of_cellSchur_eq hC' hCs hs, ← hspan, ht, SkewGluing.span_translate]
  · change (e₂ (e₁ C)).1.card < χ.parent.card
    rw [hcard]
    exact (composed_child_area_le hω hp hf hχ.1 C.2).2

end SkewRestorationTensor
