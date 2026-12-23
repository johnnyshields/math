-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/FusedWindowTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/FusedWindowTransfer.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/FusedWindowTransfer.lean (dependency closure of the cell admission)
import SkewPeriodComparison.AtomInventoryWindows
import SkewPeriodComparison.FusedAtomBridge

/-!
# Window data of empty ribbon compositions

Transfers the window clause of `lem:atom-inventory` to the virtual cut coordinates of `sec:lcm`.
The determinant lists atoms in row order; the virtual word lists them in content order.
-/

namespace SkewPeriodComparison.FusedWindowTransfer

open Finset SkewGluing
open SkewClassInflation (ConnectedProfile)
open AtomInventory AtomInventoryWindows FusedAtomBridge

private noncomputable def cutAt (A c : ℕ) (F : Finset ℕ) (i : ℕ) : ℕ :=
  (virtualCuts A c F).getD i 0

private theorem cutAt_lt {A c : ℕ} {F : Finset ℕ} {i j : ℕ}
    (hij : i < j) (hj : j < (virtualCuts A c F).length) : cutAt A c F i < cutAt A c F j := by
  have hs : (virtualCuts A c F).SortedLT := Finset.sortedLT_sort _
  change (virtualCuts A c F).getD i 0 < (virtualCuts A c F).getD j 0
  rw [List.getD_eq_getElem _ _ (hij.trans hj), List.getD_eq_getElem _ _ hj]
  exact (List.pairwise_iff_getElem.mp hs.pairwise) i j (hij.trans hj) hj hij

private theorem cutAt_le_iff {A c : ℕ} {F : Finset ℕ} {i j : ℕ}
    (hi : i < (virtualCuts A c F).length) (hj : j < (virtualCuts A c F).length) :
    cutAt A c F i ≤ cutAt A c F j ↔ i ≤ j := by
  constructor
  · intro h
    exact le_of_not_gt fun hji => (cutAt_lt hji hi).not_ge h
  · intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (cutAt_lt hlt hj).le
    · exact le_rfl

private theorem cutAt_injective {A c : ℕ} {F : Finset ℕ} {i j : ℕ}
    (hi : i < (virtualCuts A c F).length) (hj : j < (virtualCuts A c F).length)
    (h : cutAt A c F i = cutAt A c F j) : i = j :=
  le_antisymm ((cutAt_le_iff hi hj).mp h.le) ((cutAt_le_iff hj hi).mp h.ge)

private theorem mem_cuts {A c : ℕ} {F : Finset ℕ} {x : ℕ} :
    x ∈ virtualCuts A c F ↔ FusionWindows.IsCut A c F x := by
  rw [virtualCuts, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le h.1, h⟩⟩

private theorem isCut_cutAt {A c : ℕ} {F : Finset ℕ} {i : ℕ}
    (hi : i < (virtualCuts A c F).length) : FusionWindows.IsCut A c F (cutAt A c F i) := by
  apply mem_cuts.mp
  change (virtualCuts A c F).getD i 0 ∈ virtualCuts A c F
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem exists_cutAt {A c : ℕ} {F : Finset ℕ} {x : ℕ}
    (hx : FusionWindows.IsCut A c F x) : ∃ i < (virtualCuts A c F).length, cutAt A c F i = x := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_cuts.mpr hx)
  exact ⟨i, hi, (List.getD_eq_getElem _ _ hi).trans he⟩

private theorem atomsIn_cutAt {A c : ℕ} {F : Finset ℕ} {i j : ℕ}
    (hij : i ≤ j) (hj : j < (virtualCuts A c F).length) :
    FusionWindows.atomsIn A c F (cutAt A c F i) (cutAt A c F j) = j - i := by
  have hi := hij.trans_lt hj
  unfold FusionWindows.atomsIn
  rw [← Nat.card_Ico (a := i) (b := j)]
  symm
  apply Finset.card_nbij (cutAt A c F)
  · intro k hk
    obtain ⟨hik, hkj⟩ := Finset.mem_Ico.mp hk
    have hkl := hkj.trans hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨(cutAt_le_iff hi hkl).mpr hik, cutAt_lt hkj hj⟩, isCut_cutAt hkl⟩
  · intro k hk m hm he
    exact cutAt_injective ((Finset.mem_Ico.mp hk).2.trans hj)
      ((Finset.mem_Ico.mp hm).2.trans hj) he
  · intro z hz
    obtain ⟨hzI, hzC⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := exists_cutAt hzC
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hzI
    have hkj : k < j := lt_of_not_ge fun h => hhi.not_ge ((cutAt_le_iff hj hk).mpr h)
    exact ⟨k, Finset.mem_Ico.mpr ⟨(cutAt_le_iff hi hk).mp hlo, hkj⟩, rfl⟩

private theorem fused_length (w : List ℕ) (c : ℕ) (F : Finset ℕ) :
    (fusedSpanWord w c F).length = (virtualCuts w.length c F).length - 1 := by
  simp only [fusedSpanWord, List.length_zipWith, List.length_tail]
  omega

private theorem cutAt_zero {A c : ℕ} {F : Finset ℕ} (hA : 0 < A) (hF : F ⊆ Ioo 0 c) :
    0 < (virtualCuts A c F).length ∧ cutAt A c F 0 = 0 := by
  obtain ⟨i, hi, he⟩ := exists_cutAt (FusionWindows.isCut_zero hA hF)
  have hz : i = 0 := by
    by_contra hn
    have hlt := cutAt_lt (Nat.pos_of_ne_zero hn) hi
    omega
  subst i
  exact ⟨hi, he⟩

private theorem window_at {w : List ℕ} {c : ℕ} {F : Finset ℕ}
    (hA : 0 < w.length) (hF : F ⊆ Ioo 0 c) {a j : ℕ}
    (ha : a + j ≤ (fusedSpanWord w c F).length) :
    FusionWindows.IsWindow w.length c F j (cutAt w.length c F a) (cutAt w.length c F (a + j)) := by
  rw [fused_length] at ha
  have hpos := (cutAt_zero hA hF).1
  have hb : a + j < (virtualCuts w.length c F).length := by omega
  have ha' : a < (virtualCuts w.length c F).length := by omega
  exact ⟨isCut_cutAt ha', isCut_cutAt hb, (cutAt_le_iff ha' hb).mpr (by omega),
    (atomsIn_cutAt (by omega) hb).trans (by omega)⟩

private theorem exists_window_start {w : List ℕ} {c : ℕ} {F : Finset ℕ} {x y j : ℕ}
    (h : FusionWindows.IsWindow w.length c F j x y) :
    ∃ a, a + j ≤ (fusedSpanWord w c F).length ∧
      cutAt w.length c F a = x ∧ cutAt w.length c F (a + j) = y := by
  obtain ⟨hx, hy, hxy, hn⟩ := h
  obtain ⟨a, ha, rfl⟩ := exists_cutAt hx
  obtain ⟨b, hb, rfl⟩ := exists_cutAt hy
  have hab := (cutAt_le_iff ha hb).mp hxy
  rw [atomsIn_cutAt hab hb] at hn
  have he : a + j = b := by omega
  exact ⟨a, by rw [he, fused_length]; omega, rfl, by rw [he]⟩

private theorem fused_getD {w : List ℕ} {c : ℕ} {F : Finset ℕ} {i : ℕ}
    (hi : i < (fusedSpanWord w c F).length) :
    (fusedSpanWord w c F).getD i 0 = FusionWindows.span (fun z => w.getD z 0) w.length
      (cutAt w.length c F i) (cutAt w.length c F (i + 1)) := by
  have hlen := fused_length w c F
  have hi₀ : i < (virtualCuts w.length c F).length := by omega
  have hi₁ : i + 1 < (virtualCuts w.length c F).length := by omega
  change (fusedSpanWord w c F).getD i 0 = FusionWindows.span (fun z => w.getD z 0) w.length
    ((virtualCuts w.length c F).getD i 0) ((virtualCuts w.length c F).getD (i + 1) 0)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi₀, List.getD_eq_getElem _ _ hi₁]
  simp only [fusedSpanWord, List.getElem_zipWith, List.getElem_tail]

private theorem win_fused (w : List ℕ) (c : ℕ) (F : Finset ℕ) (a j : ℕ)
    (h : a + j ≤ (fusedSpanWord w c F).length) :
    win (fusedSpanWord w c F) j a = FusionWindows.span (fun z => w.getD z 0) w.length
      (cutAt w.length c F a) (cutAt w.length c F (a + j)) := by
  induction j with
  | zero => simp [win, FusionWindows.span]
  | succ j ih =>
    have hi : a + j < (fusedSpanWord w c F).length := by omega
    have hlen : a + j + 1 < (virtualCuts w.length c F).length := by
      rw [fused_length] at h
      omega
    change (∑ i ∈ Ico a (a + j + 1), (fusedSpanWord w c F).getD i 0) = _
    rw [Finset.sum_Ico_succ_top (Nat.le_add_right a j)]
    change win (fusedSpanWord w c F) j a + (fusedSpanWord w c F).getD (a + j) 0 = _
    have hlo := (cutAt_le_iff
      (by omega : a < (virtualCuts w.length c F).length)
      (by omega : a + j < (virtualCuts w.length c F).length)).mpr (Nat.le_add_right a j)
    have hhi := (cutAt_lt (Nat.lt_succ_self (a + j)) hlen).le
    have hend : (a + j).succ = a + (j + 1) := by omega
    rw [ih hi.le, fused_getD hi, ← FusionWindows.span_add _ hlo hhi, hend]

/-- The maximum on the fused span list is the maximum on pairs of virtual cuts. -/
theorem mx_fusedSpanWord (w : List ℕ) (c : ℕ) (F : Finset ℕ)
    (hA : 0 < w.length) (hF : F ⊆ Ioo 0 c) (j : ℕ) :
    Mx (fusedSpanWord w c F) j = FusionWindows.windowMax (fun z => w.getD z 0) w.length c F j := by
  apply le_antisymm
  · refine Mx_le fun a ha => ?_
    have ha' : a + j ≤ (fusedSpanWord w c F).length := by omega
    rw [win_fused w c F a j ha']
    exact FusionWindows.le_windowMax _ (window_at hA hF ha')
  · refine FusionWindows.windowMax_le _ fun x y hx => ?_
    obtain ⟨a, ha, rfl, rfl⟩ := exists_window_start (w := w) hx
    rw [← win_fused w c F a j ha]
    exact le_Mx (by omega)

private theorem sum_reverse_window {β : Type*} [AddCommMonoid β] (f : ℕ → β)
    (s : List ℕ) {a j : ℕ} (ha : a + j ≤ s.length) :
    (∑ i ∈ Ico a (a + j), f (s.reverse.getD i 0)) =
      ∑ i ∈ Ico (s.length - (a + j)) (s.length - (a + j) + j), f (s.getD i 0) := by
  let r := fun i : ℕ => s.length - (i + 1)
  refine Finset.sum_nbij' r r ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr (by dsimp [r]; omega)
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr (by dsimp [r]; omega)
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    dsimp [r]
    omega
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    dsimp [r]
    omega
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    have he : s.length - 1 - i = r i := by dsimp [r]; omega
    rw [List.getD_reverse i (by omega), he]

private theorem win_reverse (s : List ℕ) {a j : ℕ} (ha : a + j ≤ s.length) :
    win s.reverse j a = win s j (s.length - (a + j)) :=
  sum_reverse_window id s ha

private theorem mx_reverse (s : List ℕ) (j : ℕ) : Mx s.reverse j = Mx s j := by
  apply le_antisymm
  · refine Mx_le fun a ha => ?_
    simp only [List.length_reverse] at ha
    rw [win_reverse s (by omega : a + j ≤ s.length)]
    exact le_Mx (by omega)
  · refine Mx_le fun a ha => ?_
    have hb : (s.length - (a + j)) + j ≤ s.length := by omega
    have h := le_Mx (σ := s.reverse) (a := s.length - (a + j)) (k := j)
      (by simp only [List.length_reverse]; omega)
    rw [win_reverse s hb, show s.length - (s.length - (a + j) + j) = a by omega] at h
    exact h

private theorem spanWord_eq_reverse (X : ConnectedProfile) (L : List ConnectedProfile) :
    spanWord X L = ((X :: L).map spN).reverse := by
  unfold spanWord
  congr 1

/-- The atom-inventory maximum on an actual empty ribbon composition is its virtual-window
maximum. The atom lists may be obtained with `exists_atom_word`. -/
theorem windowMax_compose {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (hinner : atomFold X L = diagramProfile ω.E)
    (hparent : atomFold Y M = diagramProfile (ω.compose D)) (j : ℕ) :
    Mx ((Y :: M).map spN) j = FusionWindows.windowMax (fun z => (spanWord X L).getD z 0)
      (spanWord X L).length (span D) (horizontalEdges D) j := by
  rw [← mx_reverse ((Y :: M).map spN) j, ← spanWord_eq_reverse,
    spanWord_compose h hD X Y L M hX hY hinner hparent]
  exact mx_fusedSpanWord _ _ _ (by simp [spanWord]) (horizontalEdges_subset D) j

private theorem atomSchur_diagramProfile {D : Diagram} (hD : IsConnectedSkew D) :
    atomSchur (diagramProfile D) = cellSchur D := by
  rw [cellSchur_of_isConnectedSkew hD]
  exact (SkewClassInflation.gluingProfile_schur (diagramProfile D).2).symm

private theorem atom_length_eq_of_schur_eq (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (h : atomSchur (atomFold X L) = atomSchur (atomFold Y M)) : L.length = M.length := by
  have he := congrArg Multiset.card (atom_inventory X Y L M hX hY h)
  simp only [Multiset.coe_card, List.length_map, List.length_cons] at he
  omega

section Comparison

variable {ω η : MarkedInner} {D C : Diagram}
variable (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
variable (hD : GaugeExample.IsRibbon D) (hC : GaugeExample.IsRibbon C)
variable (hSchur : cellSchur (ω.compose D) = cellSchur (η.compose C))
variable (X Y U V : ConnectedProfile) (L M N P : List ConnectedProfile)
variable (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
variable (hU : ∀ Z ∈ U :: N, PositiveBlock Z) (hV : ∀ Z ∈ V :: P, PositiveBlock Z)
variable (hinner : atomFold X L = diagramProfile ω.E)
variable (hparent : atomFold Y M = diagramProfile (ω.compose D))
variable (hinner' : atomFold U N = diagramProfile η.E)
variable (hparent' : atomFold V P = diagramProfile (η.compose C))

include hω hη hD hC hSchur hparent hparent' in
private theorem schur_eq_of_compose :
    atomSchur (atomFold Y M) = atomSchur (atomFold V P) := by
  rw [hparent, hparent',
    atomSchur_diagramProfile (hω.1.isConnectedSkew_compose hD.1),
    atomSchur_diagramProfile (hη.1.isConnectedSkew_compose hC.1)]
  exact hSchur

include hω hη hD hC hSchur hX hY hU hV hinner hparent hinner' hparent' in
/-- Equal Schur functions of legal empty ribbon compositions give equal virtual-window maxima,
at every window size. Size zero and sizes above the common atom count have maximum zero. -/
theorem windowMax_eq_of_cellSchur_eq (j : ℕ) :
    FusionWindows.windowMax (fun z => (spanWord X L).getD z 0)
        (spanWord X L).length (span D) (horizontalEdges D) j =
      FusionWindows.windowMax (fun z => (spanWord U N).getD z 0)
        (spanWord U N).length (span C) (horizontalEdges C) j := by
  rw [← windowMax_compose hω hD X Y L M hX hY hinner hparent,
    ← windowMax_compose hη hC U V N P hU hV hinner' hparent']
  have he := schur_eq_of_compose hω hη hD hC hSchur Y V M P hparent hparent'
  have hlen := atom_length_eq_of_schur_eq Y V M P hY hV he
  cases j with
  | zero =>
    have hzero (s : List ℕ) : Mx s 0 = 0 :=
      le_antisymm (Mx_le fun a _ => (win_zero_size s a).le) (Nat.zero_le _)
    rw [hzero, hzero]
  | succ t =>
    by_cases ht : t + 1 ≤ M.length + 1
    · have ht' : t + 1 ≤ (V :: P).length := by simp only [List.length_cons]; omega
      obtain ⟨v, μ, hs⟩ := exists_isSel (Y :: M) t (by simpa using ht)
      obtain ⟨v', μ', hs'⟩ := exists_isSel (V :: P) t ht'
      exact (window_inventory Y V M P hY hV he t ht v v' μ μ' hs hs').1
    · have hzero (s : List ℕ) (hs : s.length < t + 1) : Mx s (t + 1) = 0 := by
        unfold Mx
        rw [show s.length + 1 - (t + 1) = 0 by omega]
        simp
      have hM : ((Y :: M).map spN).length < t + 1 := by
        simp only [List.length_map, List.length_cons]
        omega
      have hP : ((V :: P).map spN).length < t + 1 := by
        simp only [List.length_map, List.length_cons]
        omega
      rw [hzero _ hM, hzero _ hP]

end Comparison

/-! ### Selected span counts -/

private noncomputable def spanCounts (s : List ℕ) (j a : ℕ) : ℕ+ →₀ ℕ :=
  ∑ i ∈ Ico a (a + j), Finsupp.single ((s.getD i 0).toPNat') 1

private theorem cntW_eq_spanCounts (ℓ : List ConnectedProfile) (j a : ℕ)
    (hvalid : a + j ≤ ℓ.length) : cntW ℓ j a = spanCounts (ℓ.map spN) j a := by
  induction ℓ generalizing a j with
  | nil =>
    have hzero : j = 0 := by simp only [List.length_nil] at hvalid; omega
    subst j
    simp [cntW, spanCounts]
  | cons Z ℓ ih =>
    cases a with
    | zero =>
      cases j with
      | zero => simp [spanCounts, cntW_cons_zero_zero]
      | succ j =>
        have hz : (spN Z).toPNat' = sp Z := PNat.eq (PNat.toPNat'_coe (spN_pos Z))
        simp only [List.length_cons] at hvalid
        rw [cntW_cons_zero_succ, ih (j := j) (a := 0) (by omega)]
        unfold spanCounts
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        simp [Finset.sum_range_succ', hz, add_comm]
    | succ a =>
      simp only [List.length_cons] at hvalid
      rw [cntW_cons_succ, ih (j := j) (a := a) (by omega)]
      unfold spanCounts
      simp only [List.map_cons]
      rw [show a + 1 + j = (a + j) + 1 by omega,
        ← Finset.sum_Ico_add'
          (fun i => Finsupp.single (((spN Z :: ℓ.map spN).getD i 0).toPNat') 1) a (a + j) 1]
      simp

/-- The span-count vector in a virtual window of `j` atoms starting at cut `x`. The rank of
`x` among the surviving cuts is the number of atoms before `x`. -/
noncomputable def virtualSpanCount (w : List ℕ) (c : ℕ) (F : Finset ℕ) (j x : ℕ) : ℕ+ →₀ ℕ :=
  spanCounts (fusedSpanWord w c F) j (FusionWindows.atomsIn w.length c F 0 x)

/-- All virtual cut pairs of the given size attaining the maximum span. -/
def maximizingWindows (w : List ℕ) (c : ℕ) (F : Finset ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ range (c * w.length + 1) ×ˢ range (c * w.length + 1) |
    FusionWindows.IsWindow w.length c F j p.1 p.2 ∧
      FusionWindows.span (fun z => w.getD z 0) w.length p.1 p.2 =
        FusionWindows.windowMax (fun z => w.getD z 0) w.length c F j}

/-- Membership in the maximizing set requires a virtual window whose span attains `windowMax`.
The cut conditions already imply the coordinate bounds of the finite search. -/
theorem mem_maximizingWindows {w : List ℕ} {c j : ℕ} {F : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ maximizingWindows w c F j ↔
      FusionWindows.IsWindow w.length c F j p.1 p.2 ∧
        FusionWindows.span (fun z => w.getD z 0) w.length p.1 p.2 =
          FusionWindows.windowMax (fun z => w.getD z 0) w.length c F j := by
  rw [maximizingWindows, Finset.mem_filter]
  refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp.1.1.1),
    Finset.mem_range.mpr (Nat.lt_succ_of_le hp.1.2.1.1)⟩

/-- The multiplicity of one span-count vector among maximizing virtual windows. -/
noncomputable def selectedWindowCount (w : List ℕ) (c : ℕ) (F : Finset ℕ) (j : ℕ)
    (v : ℕ+ →₀ ℕ) : ℕ :=
  ((maximizingWindows w c F j).filter fun p => virtualSpanCount w c F j p.1 = v).card

/-- `v` is the revLex-smallest span-count vector of a maximizing virtual window, and `μ`
counts precisely the maximizing windows having that vector. -/
def IsSelectedWindow (w : List ℕ) (c : ℕ) (F : Finset ℕ) (j : ℕ)
    (v : ℕ+ →₀ ℕ) (μ : ℕ) : Prop :=
  (∃ p ∈ maximizingWindows w c F j, virtualSpanCount w c F j p.1 = v) ∧
  (∀ p ∈ maximizingWindows w c F j,
    revLex.toSyn v ≤ revLex.toSyn (virtualSpanCount w c F j p.1)) ∧
  μ = selectedWindowCount w c F j v

/-- The selected count is the unfiltered maximum count whenever every maximizing window
has the specified vector. -/
theorem selectedWindowCount_eq_maxCount {w : List ℕ} {c j : ℕ} {F : Finset ℕ} {v : ℕ+ →₀ ℕ}
    (h : ∀ p ∈ maximizingWindows w c F j, virtualSpanCount w c F j p.1 = v) :
    selectedWindowCount w c F j v =
      FusionWindows.maxCount (fun z => w.getD z 0) w.length c F j := by
  classical
  unfold selectedWindowCount
  exact congrArg Finset.card (Finset.filter_true_of_mem h)

private noncomputable def rowWindow (w : List ℕ) (c : ℕ) (F : Finset ℕ) (j a : ℕ) : ℕ × ℕ :=
  let b := (fusedSpanWord w c F).length - (a + j)
  (cutAt w.length c F b, cutAt w.length c F (b + j))

private theorem rowWindow_data {w : List ℕ} {c : ℕ} {F : Finset ℕ}
    (hA : 0 < w.length) (hF : F ⊆ Ioo 0 c)
    (Y : ConnectedProfile) (M : List ConnectedProfile)
    (hword : spanWord Y M = fusedSpanWord w c F) {j a : ℕ}
    (ha : a + j ≤ (Y :: M).length) :
    let p := rowWindow w c F j a
    FusionWindows.IsWindow w.length c F j p.1 p.2 ∧
      FusionWindows.span (fun z => w.getD z 0) w.length p.1 p.2 = win ((Y :: M).map spN) j a ∧
      virtualSpanCount w c F j p.1 = cntW (Y :: M) j a := by
  have hs : ((Y :: M).map spN) = (fusedSpanWord w c F).reverse := by
    rw [← hword, spanWord_eq_reverse, List.reverse_reverse]
  have hl : (Y :: M).length = (fusedSpanWord w c F).length := by
    simpa only [List.length_map, List.length_reverse] using congrArg List.length hs
  let b := (fusedSpanWord w c F).length - (a + j)
  have hb : b + j ≤ (fusedSpanWord w c F).length := by dsimp [b]; omega
  change FusionWindows.IsWindow w.length c F j (cutAt w.length c F b) (cutAt w.length c F (b + j)) ∧
    FusionWindows.span (fun z => w.getD z 0) w.length (cutAt w.length c F b)
        (cutAt w.length c F (b + j)) = win ((Y :: M).map spN) j a ∧
      virtualSpanCount w c F j (cutAt w.length c F b) = cntW (Y :: M) j a
  refine ⟨window_at hA hF hb, ?_, ?_⟩
  · rw [hs, win_reverse _ (by omega : a + j ≤ (fusedSpanWord w c F).length)]
    exact (win_fused w c F b j hb).symm
  · obtain ⟨hpos, hzero⟩ := cutAt_zero hA hF
    have hblt : b < (virtualCuts w.length c F).length := by rw [fused_length] at hb; omega
    have hrank : FusionWindows.atomsIn w.length c F 0 (cutAt w.length c F b) = b := by
      simpa only [hzero, Nat.sub_zero] using atomsIn_cutAt (Nat.zero_le b) hblt
    rw [virtualSpanCount, hrank, cntW_eq_spanCounts _ _ _ ha, hs]
    exact (sum_reverse_window (fun s => Finsupp.single s.toPNat' 1)
      (fusedSpanWord w c F) (by omega : a + j ≤ (fusedSpanWord w c F).length)).symm

private theorem rowWindow_inj {w : List ℕ} {c : ℕ} {F : Finset ℕ}
    (hA : 0 < w.length) (hF : F ⊆ Ioo 0 c) {j a a' : ℕ}
    (ha : a + j ≤ (fusedSpanWord w c F).length) (ha' : a' + j ≤ (fusedSpanWord w c F).length)
    (h : rowWindow w c F j a = rowWindow w c F j a') : a = a' := by
  let n := (fusedSpanWord w c F).length
  change a + j ≤ n at ha
  change a' + j ≤ n at ha'
  have hlen : n = (virtualCuts w.length c F).length - 1 := fused_length w c F
  have hpos := (cutAt_zero hA hF).1
  have he : cutAt w.length c F (n - (a + j)) = cutAt w.length c F (n - (a' + j)) :=
    congrArg Prod.fst h
  have hidx := cutAt_injective (by omega : n - (a + j) < (virtualCuts w.length c F).length)
    (by omega : n - (a' + j) < (virtualCuts w.length c F).length) he
  omega

private theorem exists_rowWindow {w : List ℕ} {c : ℕ} {F : Finset ℕ} {j : ℕ} {p : ℕ × ℕ}
    (hp : FusionWindows.IsWindow w.length c F j p.1 p.2) :
    ∃ a, a + j ≤ (fusedSpanWord w c F).length ∧ rowWindow w c F j a = p := by
  obtain ⟨b, hb, hx, hy⟩ := exists_window_start (w := w) hp
  let n := (fusedSpanWord w c F).length
  change b + j ≤ n at hb
  refine ⟨n - (b + j), by omega, Prod.ext ?_ ?_⟩
  · change cutAt w.length c F (n - (n - (b + j) + j)) = p.1
    rwa [show n - (n - (b + j) + j) = b by omega]
  · change cutAt w.length c F (n - (n - (b + j) + j) + j) = p.2
    rwa [show n - (n - (b + j) + j) = b by omega]

private theorem mem_maxWin_iff {ℓ : List ConnectedProfile} {a t : ℕ} :
    a ∈ maxWin ℓ t ↔ a + (t + 1) ≤ ℓ.length ∧
      win (ℓ.map spN) (t + 1) a = Mx (ℓ.map spN) (t + 1) := by
  simp only [maxWin, Finset.mem_filter, Finset.mem_range]
  exact and_congr_left' (by omega)

/-- A row-order selected window and its virtual cut-pair presentation have the same vector
and multiplicity. Reversal reindexes starts; it does not change their span counts. -/
theorem isSel_iff_isSelectedWindow {w : List ℕ} {c : ℕ} {F : Finset ℕ}
    (hA : 0 < w.length) (hF : F ⊆ Ioo 0 c)
    (Y : ConnectedProfile) (M : List ConnectedProfile)
    (hword : spanWord Y M = fusedSpanWord w c F) (t : ℕ) (v : ℕ+ →₀ ℕ) (μ : ℕ) :
    IsSel (Y :: M) t v μ ↔ IsSelectedWindow w c F (t + 1) v μ := by
  classical
  let j := t + 1
  let r := rowWindow w c F j
  have hlen : (Y :: M).length = (fusedSpanWord w c F).length := by
    simpa only [spanWord, List.length_reverse, List.length_map] using congrArg List.length hword
  have hmax : Mx ((Y :: M).map spN) j =
      FusionWindows.windowMax (fun z => w.getD z 0) w.length c F j := by
    rw [← mx_reverse ((Y :: M).map spN) j, ← spanWord_eq_reverse, hword]
    exact mx_fusedSpanWord w c F hA hF j
  have hcorr {a : ℕ} (ha : a + j ≤ (Y :: M).length) :
      (a ∈ maxWin (Y :: M) t ↔ r a ∈ maximizingWindows w c F j) ∧
        virtualSpanCount w c F j (r a).1 = cntW (Y :: M) j a := by
    obtain ⟨hw, hspan, hcnt⟩ := rowWindow_data hA hF Y M hword ha
    refine ⟨?_, hcnt⟩
    rw [mem_maxWin_iff, mem_maximizingWindows]
    change (a + j ≤ (Y :: M).length ∧ win ((Y :: M).map spN) j a = _) ↔
      FusionWindows.IsWindow w.length c F j (r a).1 (r a).2 ∧
        FusionWindows.span (fun z => w.getD z 0) w.length (r a).1 (r a).2 = _
    change FusionWindows.span (fun z => w.getD z 0) w.length (r a).1 (r a).2 =
      win ((Y :: M).map spN) j a at hspan
    rw [hspan, hmax]
    exact and_congr_left' ⟨fun _ => hw, fun _ => ha⟩
  have hback {p : ℕ × ℕ} (hp : p ∈ maximizingWindows w c F j) :
      ∃ a ∈ maxWin (Y :: M) t, r a = p ∧
        virtualSpanCount w c F j p.1 = cntW (Y :: M) j a := by
    obtain ⟨a, ha, he⟩ := exists_rowWindow (mem_maximizingWindows.mp hp).1
    obtain ⟨hm, hc⟩ := hcorr (ha.trans_eq hlen.symm)
    change r a = p at he
    rw [he] at hm hc
    exact ⟨a, hm.mpr hp, he, hc⟩
  have hcard : ((maxWin (Y :: M) t).filter fun a => cntW (Y :: M) j a = v).card =
      selectedWindowCount w c F j v := by
    unfold selectedWindowCount
    apply Finset.card_nbij r
    · intro a ha
      obtain ⟨ham, hav⟩ := Finset.mem_filter.mp ha
      obtain ⟨hm, hc⟩ := hcorr (mem_maxWin_iff.mp ham).1
      exact Finset.mem_filter.mpr ⟨hm.mp ham, hc.trans hav⟩
    · intro a ha a' ha' he
      exact rowWindow_inj hA hF ((mem_maxWin_iff.mp (Finset.mem_filter.mp ha).1).1.trans_eq hlen)
        ((mem_maxWin_iff.mp (Finset.mem_filter.mp ha').1).1.trans_eq hlen) he
    · intro p hp
      obtain ⟨hpm, hpv⟩ := Finset.mem_filter.mp hp
      obtain ⟨a, ha, he, hc⟩ := hback hpm
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hc.symm.trans hpv⟩, he⟩
  constructor
  · rintro ⟨⟨a, ha, he⟩, hmin, hμ⟩
    obtain ⟨hm, hc⟩ := hcorr (mem_maxWin_iff.mp ha).1
    refine ⟨⟨r a, hm.mp ha, hc.trans he⟩, ?_, hμ.trans hcard⟩
    intro p hp
    obtain ⟨b, hb, -, hc'⟩ := hback hp
    rw [hc']
    exact hmin b hb
  · rintro ⟨⟨p, hp, he⟩, hmin, hμ⟩
    obtain ⟨a, ha, -, hc⟩ := hback hp
    refine ⟨⟨a, ha, hc.symm.trans he⟩, ?_, hμ.trans hcard.symm⟩
    intro b hb
    obtain ⟨hm, hc'⟩ := hcorr (mem_maxWin_iff.mp hb).1
    rw [← hc']
    exact hmin (r b) (hm.mp hb)

/-- For an actual empty ribbon composition, the Schur-selected atom data are exactly the
selected data on virtual windows. -/
theorem isSel_iff_isSelectedWindow_compose {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (hinner : atomFold X L = diagramProfile ω.E)
    (hparent : atomFold Y M = diagramProfile (ω.compose D)) (t : ℕ)
    (v : ℕ+ →₀ ℕ) (μ : ℕ) :
    IsSel (Y :: M) t v μ ↔
      IsSelectedWindow (spanWord X L) (span D) (horizontalEdges D) (t + 1) v μ :=
  isSel_iff_isSelectedWindow (by simp [spanWord]) (horizontalEdges_subset D) Y M
    (spanWord_compose h hD X Y L M hX hY hinner hparent) t v μ

section Comparison

variable {ω η : MarkedInner} {D C : Diagram}
variable (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
variable (hD : GaugeExample.IsRibbon D) (hC : GaugeExample.IsRibbon C)
variable (hSchur : cellSchur (ω.compose D) = cellSchur (η.compose C))
variable (X Y U V : ConnectedProfile) (L M N P : List ConnectedProfile)
variable (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
variable (hU : ∀ Z ∈ U :: N, PositiveBlock Z) (hV : ∀ Z ∈ V :: P, PositiveBlock Z)
variable (hinner : atomFold X L = diagramProfile ω.E)
variable (hparent : atomFold Y M = diagramProfile (ω.compose D))
variable (hinner' : atomFold U N = diagramProfile η.E)
variable (hparent' : atomFold V P = diagramProfile (η.compose C))

include hω hη hD hC hSchur hX hY hU hV hinner hparent hinner' hparent' in
/-- Equal Schur functions of legal empty ribbon compositions give a common selected
span-count vector and a common multiplicity for every positive size in the atom range. -/
theorem exists_common_selectedWindow_of_cellSchur_eq (t : ℕ) (ht : t + 1 ≤ M.length + 1) :
    ∃ v μ, IsSelectedWindow (spanWord X L) (span D) (horizontalEdges D) (t + 1) v μ ∧
      IsSelectedWindow (spanWord U N) (span C) (horizontalEdges C) (t + 1) v μ := by
  have he := schur_eq_of_compose hω hη hD hC hSchur Y V M P hparent hparent'
  have hlen := atom_length_eq_of_schur_eq Y V M P hY hV he
  have ht' : t + 1 ≤ (V :: P).length := by simp only [List.length_cons]; omega
  obtain ⟨v, μ, hs⟩ := exists_isSel (Y :: M) t (by simpa using ht)
  obtain ⟨v', μ', hs'⟩ := exists_isSel (V :: P) t ht'
  obtain ⟨_, hv, hμ⟩ := window_inventory Y V M P hY hV he t ht v v' μ μ' hs hs'
  rw [← hv, ← hμ] at hs'
  exact ⟨v, μ,
    (isSel_iff_isSelectedWindow_compose hω hD X Y L M hX hY hinner hparent t v μ).mp hs,
    (isSel_iff_isSelectedWindow_compose hη hC U V N P hU hV hinner' hparent' t v μ).mp hs'⟩

end Comparison

private theorem atom_length_compose {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (hinner : atomFold X L = diagramProfile ω.E)
    (hparent : atomFold Y M = diagramProfile (ω.compose D)) :
    M.length + 1 = span D * (spanWord X L).length - (horizontalEdges D).card := by
  have hl := congrArg List.length (spanWord_compose h hD X Y L M hX hY hinner hparent)
  rw [fusedSpanWord_length _ _ _ (by simp [spanWord]) (horizontalEdges_subset D)] at hl
  simpa only [spanWord, List.length_reverse, List.length_map, List.length_cons] using hl

/-- The virtual words supplied by actual empty ribbon compositions with equal cell Schur
functions have equal atom counts and maxima, and share the selected vector and multiplicity
in every positive size in range. No decomposition of either parent needs to be assumed. -/
theorem window_data_of_cellSchur_eq {ω η : MarkedInner} {D C : Diagram}
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty) (hD : GaugeExample.IsRibbon D)
    (hC : GaugeExample.IsRibbon C) (hSchur : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (X U : ConnectedProfile) (L N : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hU : ∀ Z ∈ U :: N, PositiveBlock Z)
    (hinner : atomFold X L = diagramProfile ω.E) (hinner' : atomFold U N = diagramProfile η.E) :
    let w := spanWord X L
    let u := spanWord U N
    let F := horizontalEdges D
    let H := horizontalEdges C
    let n := span D * w.length - F.card
    n = span C * u.length - H.card ∧
      (∀ j, FusionWindows.windowMax (fun i => w.getD i 0) w.length (span D) F j =
        FusionWindows.windowMax (fun i => u.getD i 0) u.length (span C) H j) ∧
      ∀ j, 0 < j → j ≤ n → ∃ v μ, IsSelectedWindow w (span D) F j v μ ∧
        IsSelectedWindow u (span C) H j v μ := by
  dsimp only
  obtain ⟨Y, M, hY, hparent⟩ := exists_atom_word (diagramProfile (ω.compose D))
  obtain ⟨V, P, hV, hparent'⟩ := exists_atom_word (diagramProfile (η.compose C))
  have he := schur_eq_of_compose hω hη hD hC hSchur Y V M P hparent hparent'
  have hlen := atom_length_eq_of_schur_eq Y V M P hY hV he
  have hn := atom_length_compose hω hD X Y L M hX hY hinner hparent
  have hn' := atom_length_compose hη hC U V N P hU hV hinner' hparent'
  refine ⟨hn.symm.trans ((congrArg (· + 1) hlen).trans hn'), ?_, ?_⟩
  · exact windowMax_eq_of_cellSchur_eq hω hη hD hC hSchur X Y U V L M N P
      hX hY hU hV hinner hparent hinner' hparent'
  · intro j hj hjn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact exists_common_selectedWindow_of_cellSchur_eq hω hη hD hC hSchur X Y U V L M N P
      hX hY hU hV hinner hparent hinner' hparent' t (hjn.trans_eq hn.symm)

end SkewPeriodComparison.FusedWindowTransfer
