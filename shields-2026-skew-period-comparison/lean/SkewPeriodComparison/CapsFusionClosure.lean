/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.CornerData
import SkewPeriodComparison.FusedWindowTransfer
import SkewPeriodComparison.Arithmetic

/-!
# Finite cap geometry and fusion averaging on actual diagrams

`lem:finite-caps`: the two private content gaps separate the erosion pieces, and every cap
component lies in a component of the finite realization of the periodic hatted mark.

`lem:fusion-average`: actual empty ribbon charts supply the atom words, common atom count,
and equal window maxima. The unfused equality case uses the windows of source-word length.
-/

noncomputable section

namespace SkewPeriodComparison.CapsFusionClosure

section Caps

open CornerGluing CornerGluing.MarkedInner Finset

private theorem empty_finite_pieces {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W = ∅) :
    ω.lowerCap = ∅ ∧ ω.upperCap = ∅ ∧ ω.middle = ω.E ∧ ω.hatMarkWindow = ∅ := by
  have hw : ω.width = 0 := by simp [MarkedInner.width, hW, span, contents]
  have hs := h.1.span_eq
  rw [hw, Nat.cast_zero, add_zero] at hs
  have hmax := span_eq_of_isConnectedSkew h.1.1
  rw [hs] at hmax
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hi, hlo⟩ := mem_filter.mp hx
    have hc := (interior_content_strict h.1.1 hi).1
    rw [hw, Nat.cast_zero, add_zero] at hlo
    omega
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hi, hhi⟩ := mem_filter.mp hx
    have hc := (interior_content_strict h.1.1 hi).2
    omega
  · simp [middle, upper, hW, CornerGluing.translate]
  · simp [hatMarkWindow, hW]

/-- The actual periodic hatted mark and its finite realization are the aligned cap union;
this includes the empty-mark case. The interior of the inner is the union of its three
finite erosion pieces (`lem:finite-caps`). -/
theorem finite_cap_unions {ω : MarkedInner} (h : ω.IsLegal) :
    ω.hatMarkWindow = ω.lowerCap ∪ translate (-ω.v) ω.upperCap ∧
      ω.hatMark ω.W = (ω.lowerCap ∪ translate (-ω.v) ω.upperCap : Set (ℤ × ℤ)) ∧
      diagramInterior ω.E = ω.lowerCap ∪ diagramInterior ω.middle ∪ ω.upperCap := by
  by_cases hW : ω.W.Nonempty
  · exact ⟨h.hatMarkWindow_eq_caps hW, h.hatMark_eq_caps hW, h.interior_eq_caps hW⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hW
    obtain ⟨hl, hu, hm, hh⟩ := empty_finite_pieces h he
    simp [hl, hu, hm, hh, hatMark, he, CornerGluing.translate]

private theorem content_gap_separates {A B : Diagram} (c : ℤ)
    (hA : ∀ x ∈ A, content x < c) (hB : ∀ y ∈ B, c < content y) :
    Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ CellAdj x y := by
  constructor
  · exact Finset.disjoint_left.mpr fun x hx hy => (lt_asymm (hA x hx) (hB x hy))
  · intro x hx y hy h
    have hx' := hA x hx
    have hy' := hB y hy
    rcases content_adj h with h' | h' <;> omega

/-- The three pieces of the original erosion in `lem:finite-caps` are cell-disjoint and
pairwise nonadjacent before the upper cap is aligned. -/
theorem finite_caps_nonadjacent {ω : MarkedInner} (h : ω.IsLegal) :
    (Disjoint ω.lowerCap (diagramInterior ω.middle) ∧
      ∀ x ∈ ω.lowerCap, ∀ y ∈ diagramInterior ω.middle, ¬ CellAdj x y) ∧
    (Disjoint (diagramInterior ω.middle) ω.upperCap ∧
      ∀ x ∈ diagramInterior ω.middle, ∀ y ∈ ω.upperCap, ¬ CellAdj x y) ∧
    (Disjoint ω.lowerCap ω.upperCap ∧
      ∀ x ∈ ω.lowerCap, ∀ y ∈ ω.upperCap, ¬ CellAdj x y) := by
  by_cases hW : ω.W.Nonempty
  · have hlo (x : ℤ × ℤ) (hx : x ∈ ω.lowerCap) :
        content x < minContent ω.E + ω.width := (mem_filter.mp hx).2
    have hup (x : ℤ × ℤ) (hx : x ∈ ω.upperCap) :
        minContent ω.E + ω.period - 1 < content x := (mem_filter.mp hx).2
    refine ⟨content_gap_separates _ hlo (fun _ hy => (h.middleInterior_content hW hy).1),
      content_gap_separates _ (fun _ hx => (h.middleInterior_content hW hx).2) hup,
      content_gap_separates (minContent ω.E + ω.width) hlo ?_⟩
    intro y hy
    have he := hup y hy
    have hp := h.2.2.1.2
    omega
  · obtain ⟨hl, hu, _, _⟩ := empty_finite_pieces h (Finset.not_nonempty_iff_eq_empty.mp hW)
    simp [hl, hu]

private theorem component_contained {A B T : Diagram} (hAB : A ⊆ B) (hT : T ∈ edgeComponents A) :
    ∃ U ∈ edgeComponents B, T ⊆ U := by
  classical
  have hconn := isEdgeConnected_component hT
  obtain ⟨x, hx⟩ := hconn.1
  have hsub := (component_subset hT).trans hAB
  refine ⟨B.filter (DiagReach B x), mem_edgeComponents.mpr ⟨x, hsub hx, rfl⟩, ?_⟩
  intro y hy
  exact mem_filter.mpr ⟨hsub hy, CornerGluing.DiagReach.mono hsub (hconn.2 _ hx _ hy)⟩

/-- Each cap component, after the upper translation, lies in a component of the actual
hatted mark. This is containment of cells, not divisibility of Schur functions. -/
theorem aligned_cap_component_contained {ω : MarkedInner} (h : ω.IsLegal) :
    (∀ A ∈ edgeComponents ω.lowerCap, ∃ T ∈ edgeComponents ω.hatMarkWindow, A ⊆ T) ∧
      (∀ A ∈ edgeComponents ω.upperCap, ∃ T ∈ edgeComponents ω.hatMarkWindow,
        translate (-ω.v) A ⊆ T) := by
  rw [(finite_cap_unions h).1]
  refine ⟨fun _ hA => component_contained Finset.subset_union_left hA, ?_⟩
  intro A hA
  apply component_contained Finset.subset_union_right
  rw [edgeComponents_translate]
  exact mem_image_of_mem _ hA

end Caps

section Fusion

open Finset SkewGluing FusedAtomBridge FusionWindows
open AtomInventory
open SkewClassInflation (ConnectedProfile)
open SkewCornerDescent.CyclicWindows

private theorem getD_total (w : List ℕ) : (∑ i ∈ range w.length, w.getD i 0) = w.sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    exact add_comm _ _

private theorem atomsIn_empty {A c x y : ℕ} (hy : y ≤ c * A) :
    atomsIn A c ∅ x y = y - x := by
  unfold atomsIn
  rw [filter_eq_self.mpr, Nat.card_Ico]
  intro z hz
  exact ⟨(mem_Ico.mp hz).2.le.trans hy, by simp⟩

private theorem periodic_of_unfused_equality {a b A B g : ℕ} {e u : ℕ → ℕ}
    (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A)
    (ha : 0 < a) (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (hn : b * A = a * B) (hM : windowMax e A b ∅ A = windowMax u B a ∅ A) :
    ∃ t, A = a * t ∧ B = b * t ∧ ∀ i, u ((i + t) % B) = u (i % B) := by
  have heM : windowMax e A b ∅ A ≤ a * g := by
    apply windowMax_le
    intro x y hx
    obtain ⟨_, hy, hxy, heq⟩ := hx
    rw [atomsIn_empty hy.1] at heq
    rw [show y = x + A by omega]
    simpa only [one_mul, he] using (span_mul_period e hA x 1).le
  let _ : NeZero B := ⟨hB.ne'⟩
  have hcyc (i : ZMod B) : windowSum (fun r : ZMod B => u r.val) 1 A i ≤ a * g := by
    have h₁ : 2 * A ≤ b * A := Nat.mul_le_mul_right A hb
    have h₂ := ZMod.val_lt i
    have hEnd : i.val + A ≤ a * B := by omega
    have hWin : IsWindow B a ∅ A i.val (i.val + A) :=
      ⟨⟨(Nat.le_add_right _ _).trans hEnd, by simp⟩, ⟨hEnd, by simp⟩,
        Nat.le_add_right _ _, (atomsIn_empty hEnd).trans (Nat.add_sub_cancel_left _ _)⟩
    rw [← ZMod.natCast_zmod_val i, windowSum_zmod]
    exact (le_windowMax u hWin).trans (hM ▸ heM)
  have hAverage : A * (∑ i : ZMod B, u i.val) = Fintype.card (ZMod B) * (a * g) := by
    rw [sum_zmod, hu, ZMod.card]
    calc
      A * (b * g) = (b * A) * g := by ring
      _ = B * (a * g) := by rw [hn]; ring
  have hConstant := windows_constant_of_maximum_eq_average _ 1 A (a * g) hcyc hAverage
  have hPeriod := periodic_of_constant_windows _ 1 A (a * g) hConstant
  rw [nsmul_one] at hPeriod
  obtain ⟨t, ht⟩ := (hcop.dvd_of_dvd_mul_left (show a ∣ b * A from ⟨B, hn⟩))
  have hBt : B = b * t := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [← hn, ht]
    ring
  have hGcd : Nat.gcd A B = t := by rw [ht, hBt, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  have hSmallPeriod := zmod_periodic_gcd _ hPeriod
  rw [hGcd] at hSmallPeriod
  exact ⟨t, ht, hBt, fun i => by
    simpa only [← Nat.cast_add, ZMod.val_natCast] using hSmallPeriod (i : ZMod B)⟩

/-- `lem:fusion-average` for the actual primitive empty ribbon comparison.
The produced words are the span words of the two actual inner atom folds. The horizontal
counts refer to the supplied outer diagrams. At equality the candidate word is periodic
also when both horizontal counts vanish. -/
theorem fusion_average_of_actual_compositions {ω η : MarkedInner} {D C : Diagram}
    {a b g : ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) (hC : GaugeExample.IsRibbon C)
    (hDcard : D.card = b) (hCcard : C.card = a)
    (hE : SkewGluing.span ω.E = a * g) (hU : SkewGluing.span η.E = b * g)
    (hSchur : cellSchur (ω.compose D) = cellSchur (η.compose C)) :
    ∃ (X Y : ConnectedProfile) (L M : List ConnectedProfile),
      (∀ Z ∈ X :: L, PositiveBlock Z) ∧ (∀ Z ∈ Y :: M, PositiveBlock Z) ∧
      atomFold X L = diagramProfile ω.E ∧ atomFold Y M = diagramProfile η.E ∧
      let w := spanWord X L
      let u := spanWord Y M
      let f := (horizontalEdges D).card
      let h := (horizontalEdges C).card
      b * w.length - f = a * u.length - h ∧
      u.length ≤ w.length ∧ (0 < h → f ≤ h) ∧
      (f = h → ∃ t : ℕ, 0 < t ∧ w.length = a * t ∧ u.length = b * t ∧
        ∀ i : ℕ, u.getD ((i + t) % u.length) 0 = u.getD (i % u.length) 0) := by
  have hbD : SkewGluing.span D = b := (SkewRibbonPeriod.IsRibbon.card_eq_span hD).symm.trans hDcard
  have haC : SkewGluing.span C = a := (SkewRibbonPeriod.IsRibbon.card_eq_span hC).symm.trans hCcard
  obtain ⟨X, L, hX, hFoldX⟩ := exists_atom_word (diagramProfile ω.E)
  obtain ⟨Y, M, hY, hFoldY⟩ := exists_atom_word (diagramProfile η.E)
  let w := spanWord X L
  let u := spanWord Y M
  let F := horizontalEdges D
  let H := horizontalEdges C
  have hf : F ⊆ Ioo 0 b := hbD ▸ horizontalEdges_subset D
  have hh : H ⊆ Ioo 0 a := haC ▸ horizontalEdges_subset C
  obtain ⟨hn, hM, _⟩ := FusedWindowTransfer.window_data_of_cellSchur_eq hω hη hD hC hSchur
    X Y L M hX hY hFoldX hFoldY
  rw [hbD, haC] at hn hM
  change b * w.length - F.card = a * u.length - H.card at hn
  change (∀ j, windowMax (fun i => w.getD i 0) w.length b F j =
    windowMax (fun i => u.getD i 0) u.length a H j) at hM
  have hwpos : 0 < w.length := by simp [w, spanWord]
  have hupos : 0 < u.length := by simp [u, spanWord]
  have hw : (∑ i ∈ range w.length, w.getD i 0) = a * g :=
    (getD_total w).trans ((spanWord_profile hω.1.1.1 X L hX hFoldX).1.trans hE)
  have hu : (∑ i ∈ range u.length, u.getD i 0) = b * g :=
    (getD_total u).trans ((spanWord_profile hη.1.1.1 Y M hY hFoldY).1.trans hU)
  have hg : 0 < g := by
    have h : 0 < SkewGluing.span ω.E := card_pos.mpr (hω.1.1.1.2.1.image _)
    rw [hE] at h
    exact Nat.pos_of_mul_pos_left h
  have hfBound : F.card ≤ b - 1 := by simpa using card_le_card hf
  have hhBound : H.card ≤ a - 1 := by simpa using card_le_card hh
  have hfProd : F.card ≤ b * w.length :=
    (hfBound.trans (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_right _ hwpos)
  have hhProd : H.card ≤ a * u.length :=
    (hhBound.trans (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_right _ hupos)
  have hnZ :
      (b : ℤ) * w.length - F.card = (a : ℤ) * u.length - H.card := by
    have e := congrArg (fun x : ℕ => (x : ℤ)) hn
    rw [Nat.cast_sub hfProd, Nat.cast_sub hhProd, Nat.cast_mul, Nat.cast_mul] at e
    exact e
  have hBA : u.length ≤ w.length := by
    have hhZ : (H.card : ℤ) + 1 ≤ a := by exact_mod_cast (show H.card + 1 ≤ a by omega)
    exact_mod_cast atom_count_ge (by exact_mod_cast hab) (Int.natCast_nonneg b)
      (Int.natCast_nonneg w.length) (Int.natCast_nonneg F.card) (by omega) hnZ
  have hPositive (h : 0 < H.card) :=
    fusion_average_of_eq hab hb hcop hwpos hupos hg hf hh hw hu hn h (fun j => (hM j).symm)
  refine ⟨X, Y, L, M, hX, hY, hFoldX, hFoldY, hn, hBA, fun h => (hPositive h).1, ?_⟩
  intro heq
  change F.card = H.card at heq
  have hperiod : ∃ t, w.length = a * t ∧ u.length = b * t ∧
      ∀ i : ℕ, u.getD ((i + t) % u.length) 0 = u.getD (i % u.length) 0 := by
    by_cases hpos : 0 < H.card
    · exact (hPositive hpos).2 heq
    · have hF₀ : F = ∅ := card_eq_zero.mp (by omega)
      have hH₀ : H = ∅ := card_eq_zero.mp (by omega)
      apply periodic_of_unfused_equality hb hcop hwpos hupos hBA (by omega) hw hu
      · simpa only [hF₀, hH₀, card_empty, Nat.sub_zero] using hn
      · simpa only [hF₀, hH₀] using hM w.length
  obtain ⟨t, hwt, hut, hp⟩ := hperiod
  refine ⟨t, Nat.pos_of_ne_zero ?_, hwt, hut, hp⟩
  intro he
  rw [he, mul_zero] at hwt
  omega

end Fusion

end SkewPeriodComparison.CapsFusionClosure
