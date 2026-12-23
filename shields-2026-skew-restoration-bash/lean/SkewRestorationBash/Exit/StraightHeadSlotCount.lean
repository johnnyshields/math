/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotReach
import SkewRestorationBash.Exit.StraightHeadSlotNonzero
import SkewRestorationBash.Exit.CellsPlacedChild

/-!
# Splitting the grid-window product into children, centrals and free heads

Among the surviving boundaries `s < 2M + 1`, the odd ones are the vacant central windows, the even
ones `2j` with `j` occupied are the child windows, and the remaining even ones are the head
windows.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
/-- The surviving boundaries split by kind. -/
theorem prod_surviving_split {K : Type*} [CommMonoid K] (occ : ℕ → Prop) [DecidablePred occ]
    (hd : ∀ j, occ j → ¬ occ (j + 1)) (M : ℕ) (hocc : ∀ j, occ j → j < M) (W : ℕ → K) (f : K) (g : ℕ → K)
    (hf : ∀ j, j < M → occ j → W (2 * j) = f) (hc : ∀ j, j < M → ¬ occ j → W (2 * j + 1) = g j) :
    ∏ s ∈ (Finset.range (2 * M + 1)).filter (fun s => ¬ slotSkipped occ s), W s =
      f ^ ((Finset.range M).filter occ).card *
        (∏ j ∈ (Finset.range M).filter (fun j => ¬ occ j), g j) *
        ∏ s ∈ (Finset.range (2 * M + 1)).filter
          (fun s => ¬ slotSkipped occ s ∧ s % 2 = 0 ∧ ¬ occ (s / 2)), W s := by
  set S := (Finset.range (2 * M + 1)).filter (fun s => ¬ slotSkipped occ s) with hS
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun s => s % 2 = 1)]
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun s => ¬ s % 2 = 1))
    (fun s => occ (s / 2))]
  have hodd : S.filter (fun s => s % 2 = 1) =
      ((Finset.range M).filter (fun j => ¬ occ j)).image (fun j => 2 * j + 1) := by
    ext s
    simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨hs, hn⟩, ho⟩
      exact ⟨s / 2, ⟨by omega, fun h => hn ⟨s / 2, h, Or.inl (by omega)⟩⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hno⟩, rfl⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rintro ⟨j', hj', h | h⟩
      · have : j' = j := by omega
        subst this; exact hno hj'
      · omega
  have hchild : (S.filter (fun s => ¬ s % 2 = 1)).filter (fun s => occ (s / 2)) =
      ((Finset.range M).filter occ).image (fun j => 2 * j) := by
    ext s
    simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hs, hn⟩, ho⟩, h⟩
      exact ⟨s / 2, ⟨hocc _ h, h⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hoj⟩, rfl⟩
      have hs : 2 * j < 2 * M + 1 := by omega
      refine ⟨⟨⟨hs, ?_⟩, by omega⟩, by simpa using hoj⟩
      rintro ⟨j', hj', h | h⟩
      · omega
      · have h1 : j = j' + 1 := by omega
        subst h1
        exact hd j' hj' hoj
  have hhead : (S.filter (fun s => ¬ s % 2 = 1)).filter (fun s => ¬ occ (s / 2)) =
      (Finset.range (2 * M + 1)).filter
        (fun s => ¬ slotSkipped occ s ∧ s % 2 = 0 ∧ ¬ occ (s / 2)) := by
    ext s
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hs, hn⟩, ho⟩, h⟩
      exact ⟨hs, hn, by omega, h⟩
    · rintro ⟨hs, hn, he, h⟩
      exact ⟨⟨⟨hs, hn⟩, by omega⟩, h⟩
  rw [hodd, hchild, hhead, Finset.prod_image (fun a _ b _ h => by omega),
    Finset.prod_image (fun a _ b _ h => by omega)]
  have ec : ∏ x ∈ (Finset.range M).filter (fun j => ¬ occ j), W (2 * x + 1) =
      ∏ x ∈ (Finset.range M).filter (fun j => ¬ occ j), g x :=
    Finset.prod_congr rfl fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hc j (Finset.mem_range.mp hj1) hj2
  have ef : ∏ x ∈ (Finset.range M).filter occ, W (2 * x) =
      f ^ ((Finset.range M).filter occ).card :=
    Finset.prod_eq_pow_card fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hf j (Finset.mem_range.mp hj1) hj2
  rw [ec, ef]
  ac_rfl

/-- A placed block lies strictly below the top of the chart. -/
theorem placed_end_lt {H : Diagram} (hH : IsConnectedSkew H) {n c S : ℕ} (hspan : span H = n + 1)
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) : c + S < n + 1 := by
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have hSE : SkewCoframeRigidity.Coframe.span E = S := by omega
  have hl : E.col (Fin.last m) = 0 := en
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  have hspB : SkewCoframeRigidity.Coframe.span (chartBeta H) = span H := by
    apply Int.ofNat_injective
    exact (SkewCoframeRigidity.Coframe.row_zero_eq (chartBeta H)
      (cellProfile H).2.zeta_last).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hH).symm
  have h0 := hr 0
  have h3 := SkewCoframeRigidity.Coframe.rowPos_lt_span (chartBeta H) (e 0).val
  rw [hspB, hspan] at h3
  omega

open scoped Classical in
/-- The window at boundary `s` of a diagram, between `s` and the next surviving boundary. -/
noncomputable def slotWin (H : Diagram) {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p w₀ : ℕ) (s : ℕ) : CohField :=
  properWindowDet P hT (headCutSeq p w₀ s) (headCutSeq p w₀ (slotNext
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))) s))

open scoped Classical in
theorem slotWindow_eq_slotWin (H : Diagram) {r n : ℕ} (P : Profile r)
    (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w₀ u : ℕ) :
    slotWindow H P hT p w₀ u = slotWin H P hT p w₀
      (slotIdx (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))) u) :=
  rfl

open scoped Classical in
/-- The proper determinant is `f ^ r` times the product of the vacant central windows times the
product of the free-head windows, once every child window is `f`. -/
theorem det_proper_split {H : Diagram} (hH : IsConnectedSkew H) {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hG : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p) (f : CohField)
    (hf : ∀ j, j < M → PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) →
      properWindowDet (cellProfile H).2 hT (j * p) ((j + 1) * p + w₀ + 1) = f) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT)).det =
      f ^ ((Finset.range M).filter
          (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))).card *
        (∏ j ∈ (Finset.range M).filter
          (fun j => ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))),
          properWindowDet (cellProfile H).2 hT (headCutSeq p w₀ (2 * j + 1))
            (headCutSeq p w₀ (2 * j + 2))) *
        ∏ s ∈ (Finset.range (2 * M + 1)).filter
          (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
            (j * p + (p + w₀))) s ∧ s % 2 = 0 ∧
            ¬ PlacedPositiveComponent (chartBeta H) ((s / 2) * p) ((s / 2) * p + (p + w₀))),
          slotWin H (cellProfile H).2 hT p w₀ s := by
  have hspan : span H = n + 1 := by
    have := SkewRibbonPeriod.span_eq_xi_zero hH
    rw [hT] at this
    exact_mod_cast this
  set occ : ℕ → Prop := fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))
    with hocc
  have hd : ∀ j, occ j → ¬ occ (j + 1) := by
    intro j h1 h2
    refine cells_placed_disjoint h1 h2 ?_ ?_ <;>
      · have : (j + 1) * p = j * p + p := by ring
        omega
  have hlt : ∀ j, occ j → j < M := by
    intro j hj
    have h := placed_end_lt hH hspan hj
    by_contra hge
    have : M * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
    omega
  rw [det_proper_slotWindows hT hN hw hG]
  have hW : ∀ s, 2 * M + 1 ≤ s → slotWin H (cellProfile H).2 hT p w₀ s = 1 := by
    intro s hs
    unfold slotWin
    apply properWindowDet_empty
    intro i ⟨h1, _⟩
    have h2 := headCutSeq_monotone p w₀ hw hs
    rw [headCutSeq_odd] at h2
    have := (wholeProperRows (cellProfile H).2 hT i).isLt
    omega
  have e1 : ∏ u ∈ Finset.range (2 * M + 1), slotWindow H (cellProfile H).2 hT p w₀ u =
      ∏ u ∈ Finset.range (2 * M + 1), slotWin H (cellProfile H).2 hT p w₀ (slotIdx occ u) := rfl
  rw [e1, prod_slotIdx_eq occ hd M _ hW]
  refine prod_surviving_split occ hd M hlt _ f
    (fun j => properWindowDet (cellProfile H).2 hT (headCutSeq p w₀ (2 * j + 1))
      (headCutSeq p w₀ (2 * j + 2))) ?_ ?_
  · intro j hj ho
    unfold slotWin
    rw [slotNext_occ occ j ho, headCutSeq_even, show 2 * j + 3 = 2 * (j + 1) + 1 by ring,
      headCutSeq_odd]
    exact hf j hj ho
  · intro j hj ho
    unfold slotWin
    rw [slotNext_odd]

end SkewRestorationBash
