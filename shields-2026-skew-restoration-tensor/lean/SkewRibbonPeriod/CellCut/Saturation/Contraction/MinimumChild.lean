-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/MinimumChild.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/MinimumChild.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/MinimumChild.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Contraction.UnitDeletion
import SkewRibbonPeriod.CellCut.Saturation.Contraction.RibbonCoarsening

/-!
# The minimum child of a gap-0/1 board

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the paragraph on the unique minimum child `B_Z`:
`Q_{B_Z}^{[c+1]} = Q_{β₀}` and `q_{c+1} = Q_{β₀}`.

For a board with `Y i < X i`, upper Hessenberg shape and adjacent gaps `X (j+1) - Y j ∈ {0, 1}`,
the units `X i = Y j` are exactly the subdiagonal gap-zero positions, and `c` is the number of
gap-one edges.  The retained rows are row `0` and the rows just below the gap-one edges; the
retained columns are the gap-one edges and the last column.  The retained matrix is the
Jacobi--Trudi matrix of the ribbon with row boundaries `P a = 1 - X (ρ a)`, `P (c+1) = -Y (s-1)`,
so `ψ_{c+1}` of the signed numerator is `(-1)^c` times its determinant.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

variable {s : ℕ} {X Y : Fin s → ℤ}

theorem retDet_eq (hX : StrictAnti X) (hY : StrictAnti Y) (S : Finset (Fin s))
    (hS : Matched X Y S) {d : ℕ} (hd : s - S.card = d) (ρ γ : Fin d → Fin s)
    (hρ : StrictMono ρ) (hγ : StrictMono γ) (hρr : ∀ x, x ∈ Set.range ρ ↔ x ∉ S)
    (hγr : ∀ x, x ∈ Set.range γ ↔ x ∉ S.image (uMap X Y)) :
    retDet X Y S = (Matrix.of fun a b : Fin d => complete (X (ρ a) - Y (γ b) - 1)).det := by
  subst hd
  have hc := card_compl_image_uMap hX hY S hS
  have hr : Sᶜ.card = s - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [retDet, dif_pos hc]
  have e1 : ρ = ⇑(Sᶜ.orderEmbOfFin hr) :=
    Finset.orderEmbOfFin_unique hr (fun x => Finset.mem_compl.mpr ((hρr _).mp ⟨x, rfl⟩)) hρ
  have e2 : γ = ⇑((S.image (uMap X Y))ᶜ.orderEmbOfFin hc) :=
    Finset.orderEmbOfFin_unique hc (fun x => Finset.mem_compl.mpr ((hγr _).mp ⟨x, rfl⟩)) hγ
  rw [← e1, ← e2]

theorem mem_unitRows (hr : ∀ i, Y i < X i) (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hY : StrictAnti Y) (i : Fin s) :
    i ∈ unitRows X Y ↔ ∃ h : 0 < i.val, X i = Y ⟨i.val - 1, by omega⟩ := by
  unfold unitRows
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have h1 : j.val + 1 = i.val := by
      rcases lt_trichotomy (j.val + 1) i.val with h | h | h
      · have := hH i j h; rw [← hj] at this; omega
      · exact h
      · have h2 : i ≤ j := by rw [Fin.le_def]; omega
        have := hY.antitone h2
        have := hr i
        omega
    refine ⟨by omega, ?_⟩
    rw [← hj]; congr 1; ext; simp; omega
  · rintro ⟨h, he⟩
    exact ⟨_, he.symm⟩

variable (X Y) in
/-- The gap-one edges `j`: those with `X (j+1) - Y j = 1`. -/
def gapOne : Finset (Fin s) :=
  Finset.univ.filter fun j => ∃ k : Fin s, k.val = j.val + 1 ∧ X k - Y j = 1

theorem gapOne_lt {j : Fin s} (h : j ∈ gapOne X Y) : j.val + 1 < s := by
  simp only [gapOne, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨k, hk, _⟩ := h
  have := k.2; omega

theorem mem_gapOne {j : Fin s} (hj : j.val + 1 < s) :
    j ∈ gapOne X Y ↔ X ⟨j.val + 1, hj⟩ - Y j = 1 := by
  simp only [gapOne, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, h⟩
    have : k = ⟨j.val + 1, hj⟩ := Fin.ext hk
    rwa [this] at h
  · intro h; exact ⟨_, rfl, h⟩

variable (X Y) in
/-- The increasing enumeration of the gap-one edges. -/
noncomputable def geE : Fin (gapOne X Y).card ↪o Fin s := (gapOne X Y).orderEmbOfFin rfl

theorem geE_mem (x : Fin (gapOne X Y).card) : geE X Y x ∈ gapOne X Y :=
  Finset.orderEmbOfFin_mem _ _ _

theorem mem_geE_range {j : Fin s} : j ∈ Set.range (geE X Y) ↔ j ∈ gapOne X Y := by
  unfold geE
  rw [Finset.range_orderEmbOfFin]
  simp

variable (X Y) in
/-- The retained rows: row `0`, then the rows just below the gap-one edges. -/
noncomputable def rowE (hs : 1 ≤ s) : Fin ((gapOne X Y).card + 1) → Fin s := fun a =>
  if h : a.val = 0 then ⟨0, hs⟩ else
    ⟨(geE X Y ⟨a.val - 1, by have := a.2; omega⟩).val + 1,
      gapOne_lt (geE_mem _)⟩

variable (X Y) in
/-- The retained columns: the gap-one edges, then the last column. -/
noncomputable def colE (hs : 1 ≤ s) : Fin ((gapOne X Y).card + 1) → Fin s := fun b =>
  if h : b.val < (gapOne X Y).card then geE X Y ⟨b.val, h⟩ else ⟨s - 1, by omega⟩

theorem rowE_strictMono (hs : 1 ≤ s) : StrictMono (rowE X Y hs) := by
  intro a b hab
  have ha := a.2; have hb := b.2
  have hab' : a.val < b.val := hab
  unfold rowE
  by_cases h0 : a.val = 0
  · have h1 : b.val ≠ 0 := by omega
    rw [dif_pos h0, dif_neg h1, Fin.lt_def]; simp
  · have h1 : b.val ≠ 0 := by omega
    rw [dif_neg h0, dif_neg h1, Fin.lt_def]
    have : geE X Y ⟨a.val - 1, by omega⟩ < geE X Y ⟨b.val - 1, by omega⟩ :=
      (geE X Y).strictMono (by rw [Fin.lt_def]; simp; omega)
    have := Fin.lt_def.mp this
    simp only; omega

theorem colE_strictMono (hs : 1 ≤ s) : StrictMono (colE X Y hs) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  have hb := b.2
  unfold colE
  by_cases h1 : b.val < (gapOne X Y).card
  · have h0 : a.val < (gapOne X Y).card := by omega
    rw [dif_pos h0, dif_pos h1]
    exact (geE X Y).strictMono (by rw [Fin.lt_def]; simpa using hab')
  · have h0 : a.val < (gapOne X Y).card := by omega
    rw [dif_pos h0, dif_neg h1, Fin.lt_def]
    have := gapOne_lt (geE_mem (X := X) (Y := Y) ⟨a.val, h0⟩)
    simp only; omega

section Ranges

variable (hs : 1 ≤ s) (hX : StrictAnti X) (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
  (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
  (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)

include hY hr hH in
theorem uMap_val {i : Fin s} (hi : i ∈ unitRows X Y) : (uMap X Y i).val = i.val - 1 := by
  obtain ⟨h, he⟩ := (mem_unitRows hr hH hY i).mp hi
  have := Y_uMap (X := X) (Y := Y) (i := i) ((matched_unitRows X Y) i hi)
  have h2 : uMap X Y i = ⟨i.val - 1, by omega⟩ := hY.injective (by rw [this, he])
  rw [h2]

theorem rowE_zero (hs : 1 ≤ s) {a : Fin ((gapOne X Y).card + 1)} (h : a.val = 0) :
    rowE X Y hs a = ⟨0, hs⟩ := by
  unfold rowE; rw [dif_pos h]

theorem rowE_pos (hs : 1 ≤ s) {a : Fin ((gapOne X Y).card + 1)} (h : a.val ≠ 0) :
    rowE X Y hs a = ⟨(geE X Y ⟨a.val - 1, by have := a.2; omega⟩).val + 1,
      gapOne_lt (geE_mem _)⟩ := by
  unfold rowE; rw [dif_neg h]

include hs hY hr hH hg in
theorem rowE_range (x : Fin s) : x ∈ Set.range (rowE X Y hs) ↔ x ∉ unitRows X Y := by
  constructor
  · rintro ⟨a, rfl⟩ hmem
    obtain ⟨h, he⟩ := (mem_unitRows hr hH hY _).mp hmem
    by_cases h0 : a.val = 0
    · rw [rowE_zero hs h0] at h; exact absurd h (by simp)
    · have hj := geE_mem (X := X) (Y := Y) ⟨a.val - 1, by have := a.2; omega⟩
      have hlt := gapOne_lt hj
      have h1 := (mem_gapOne hlt).mp hj
      simp only [rowE_pos hs h0] at he
      simp only [Nat.add_sub_cancel] at he
      simp only [Fin.eta] at he
      rw [he] at h1; omega
  · intro hx
    rw [mem_unitRows hr hH hY] at hx
    by_cases h0 : x.val = 0
    · exact ⟨⟨0, by omega⟩, by rw [rowE_zero hs (by simp)]; exact Fin.ext (by simp [h0])⟩
    · have hpos : 0 < x.val := by omega
      have hne : X x ≠ Y ⟨x.val - 1, by omega⟩ := fun he => hx ⟨hpos, he⟩
      have hg1 := hg ⟨x.val - 1, by omega⟩ x (by show x.val = x.val - 1 + 1; omega)
      have hj : (⟨x.val - 1, by omega⟩ : Fin s) ∈ gapOne X Y := by
        rw [mem_gapOne (by show x.val - 1 + 1 < s; omega)]
        have e : (⟨(x.val - 1) + 1, by omega⟩ : Fin s) = x := Fin.ext (by show x.val - 1 + 1 = x.val; omega)
        simp only [e]
        rcases hg1 with h | h
        · exact absurd (by omega) hne
        · exact h
      obtain ⟨y, hy⟩ := mem_geE_range.mpr hj
      refine ⟨⟨y.val + 1, by have := y.2; omega⟩, ?_⟩
      rw [rowE_pos hs (by show ¬ (y.val + 1 = 0); omega)]
      apply Fin.ext
      have : (geE X Y ⟨y.val + 1 - 1, by have := y.2; omega⟩) = ⟨x.val - 1, by omega⟩ := by
        rw [← hy]; congr 1
      simp only [this]; omega

theorem colE_lt (hs : 1 ≤ s) {b : Fin ((gapOne X Y).card + 1)} (h : b.val < (gapOne X Y).card) :
    colE X Y hs b = geE X Y ⟨b.val, h⟩ := by
  unfold colE; rw [dif_pos h]

theorem colE_last (hs : 1 ≤ s) {b : Fin ((gapOne X Y).card + 1)} (h : ¬ b.val < (gapOne X Y).card) :
    colE X Y hs b = ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := by
  unfold colE; rw [dif_neg h]

include hs hY hr hH hg in
theorem colE_range (x : Fin s) :
    x ∈ Set.range (colE X Y hs) ↔ x ∉ (unitRows X Y).image (uMap X Y) := by
  constructor
  · rintro ⟨b, rfl⟩ hmem
    obtain ⟨i, hi, hiu⟩ := Finset.mem_image.mp hmem
    have hv := uMap_val hY hr hH hi
    rw [hiu] at hv
    obtain ⟨hpos, he⟩ := (mem_unitRows hr hH hY i).mp hi
    by_cases hb : b.val < (gapOne X Y).card
    · rw [colE_lt hs hb] at hv
      have hj := geE_mem (X := X) (Y := Y) ⟨b.val, hb⟩
      have hlt := gapOne_lt hj
      have h1 := (mem_gapOne hlt).mp hj
      have hi' : i = ⟨(geE X Y ⟨b.val, hb⟩).val + 1, hlt⟩ := Fin.ext (by simp only; omega)
      subst hi'
      simp only [Nat.add_sub_cancel, Fin.eta] at he
      rw [he] at h1; omega
    · rw [colE_last hs hb] at hv
      have := i.2
      simp only at hv; omega
  · intro hx
    by_cases hxs : x.val + 1 = s
    · refine ⟨⟨(gapOne X Y).card, by omega⟩, ?_⟩
      rw [colE_last hs (by show ¬ (gapOne X Y).card < (gapOne X Y).card; omega)]
      exact Fin.ext (by simp only; omega)
    · have hlt : x.val + 1 < s := by have := x.2; omega
      have hg1 := hg x ⟨x.val + 1, hlt⟩ rfl
      rcases hg1 with h0 | h1
      · exfalso
        apply hx
        have hi : (⟨x.val + 1, hlt⟩ : Fin s) ∈ unitRows X Y := by
          rw [mem_unitRows hr hH hY]
          refine ⟨by simp, ?_⟩
          simp only [Nat.add_sub_cancel, Fin.eta]
          omega
        refine Finset.mem_image.mpr ⟨_, hi, Fin.ext ?_⟩
        rw [uMap_val hY hr hH hi]; simp
      · have hj : x ∈ gapOne X Y := (mem_gapOne hlt).mpr h1
        obtain ⟨y, hy⟩ := mem_geE_range.mpr hj
        refine ⟨⟨y.val, by have := y.2; omega⟩, ?_⟩
        rw [colE_lt hs (by simpa using y.2)]
        exact hy

end Ranges

variable (X Y) in
/-- The row boundaries of the minimum child ribbon `β₀`: `P a = 1 - X (ρ a)` for `a ≤ c`, and
`P (c+1) = -Y (s-1)`. -/
noncomputable def childBoundary (hs : 1 ≤ s) : ℕ → ℤ := fun n =>
  if h : n < (gapOne X Y).card + 1 then 1 - X (rowE X Y hs ⟨n, h⟩)
  else -Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩

theorem childBoundary_row (hs : 1 ≤ s) (a : Fin ((gapOne X Y).card + 1)) :
    childBoundary X Y hs a.val = 1 - X (rowE X Y hs a) := by
  unfold childBoundary; rw [dif_pos a.2]

section Child

variable (hs : 1 ≤ s) (hX : StrictAnti X) (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
  (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
  (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)

include hs hY hr hH hg in
theorem childBoundary_col (b : Fin ((gapOne X Y).card + 1)) :
    childBoundary X Y hs (b.val + 1) = -Y (colE X Y hs b) := by
  by_cases hb : b.val < (gapOne X Y).card
  · have h1 : b.val + 1 < (gapOne X Y).card + 1 := by omega
    unfold childBoundary
    rw [dif_pos h1, rowE_pos hs (by simp only; omega)]
    have hj := geE_mem (X := X) (Y := Y) ⟨b.val + 1 - 1, by omega⟩
    have hlt := gapOne_lt hj
    have h2 := (mem_gapOne hlt).mp hj
    have e : (⟨b.val + 1 - 1, by omega⟩ : Fin ((gapOne X Y).card)) = ⟨b.val, hb⟩ :=
      Fin.ext (by simp)
    rw [colE_lt hs hb]
    simp only [e] at h2 ⊢
    linarith
  · have h1 : ¬ b.val + 1 < (gapOne X Y).card + 1 := by omega
    unfold childBoundary
    rw [dif_neg h1, colE_last hs hb]

include hs hX hY hr hH hg in
theorem card_retained : s - (unitRows X Y).card = (gapOne X Y).card + 1 := by
  have hρ := rowE_strictMono (X := X) (Y := Y) hs
  have : (unitRows X Y)ᶜ = Finset.univ.image (rowE X Y hs) := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
    have := rowE_range hs hY hr hH hg x
    rw [Set.mem_range] at this
    exact this.symm
  have h2 := congrArg Finset.card this
  rw [Finset.card_compl, Finset.card_image_of_injective _ hρ.injective] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

include hs hX hY hr hH hg in
/-- **The minimum child** (`Q_{B_Z}^{[c+1]} = Q_{β₀}`): at the layer `c + 1`, the contraction of
the signed numerator of a gap-0/1 board is `(-1)^c` times the determinant of the ribbon with
row boundaries `childBoundary`, where `c` is the number of gap-one edges. -/
theorem psi_boardQ_child :
    psi ((gapOne X Y).card + 1) (boardQ X Y) =
      (-1) ^ (gapOne X Y).card * ribbonDet (childBoundary X Y hs) ((gapOne X Y).card + 1) := by
  have hd := card_retained hs hX hY hr hH hg
  have hmin := psi_boardQ_minimum hX hY (by omega)
  rw [hd] at hmin
  rw [hmin]
  have hsign : unitSign X Y (unitRows X Y) = 1 := by
    apply unitSign_subdiagonal
    intro i hi
    have h1 := uMap_val hY hr hH hi
    have h2 := ((mem_unitRows hr hH hY i).mp hi).1
    omega
  rw [hsign, one_mul, Nat.add_sub_cancel]
  congr 1
  rw [retDet_eq hX hY (unitRows X Y) (matched_unitRows X Y) hd (rowE X Y hs) (colE X Y hs)
    (rowE_strictMono hs) (colE_strictMono hs) (rowE_range hs hY hr hH hg)
    (colE_range hs hY hr hH hg)]
  unfold ribbonDet leadDet
  congr 1
  ext a b
  simp only [Matrix.of_apply, ribbonArr]
  rw [childBoundary_col hs hY hr hH hg b, childBoundary_row hs a]
  congr 1
  ring_nf

include hs hX hY hr hH hg in
theorem childBoundary_lt_succ (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i) (n : ℕ)
    (hn : n ≤ (gapOne X Y).card) :
    childBoundary X Y hs n < childBoundary X Y hs (n + 1) := by
  by_cases hlt : n < (gapOne X Y).card
  · have h1 := childBoundary_row (X := X) (Y := Y) hs ⟨n, by omega⟩
    have h2 := childBoundary_row (X := X) (Y := Y) hs ⟨n + 1, by omega⟩
    have := hX (rowE_strictMono (X := X) (Y := Y) hs
      (show (⟨n, by omega⟩ : Fin ((gapOne X Y).card + 1)) < ⟨n + 1, by omega⟩ from by
        rw [Fin.lt_def]; simp))
    simp only at h1 h2
    omega
  · have hnc : n = (gapOne X Y).card := by omega
    have hc : (gapOne X Y).card < (gapOne X Y).card + 1 := by omega
    have h1 := childBoundary_row (X := X) (Y := Y) hs ⟨n, by omega⟩
    have h2 := childBoundary_col hs hY hr hH hg (⟨n, by omega⟩ : Fin ((gapOne X Y).card + 1))
    rw [colE_last hs (by simp only; omega)] at h2
    simp only at h1 h2
    rw [h1, h2]
    set i := rowE X Y hs ⟨n, by omega⟩ with hi
    have hsl : i.val ≤ s - 1 := by have := i.2; omega
    have hY' : ∀ j : Fin s, j.val < s - 1 → Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ < Y j :=
      fun j hj => hY (by rw [Fin.lt_def]; simpa using hj)
    rcases Nat.lt_or_ge i.val (s - 1) with h | h
    · have := hY' i h
      have := hr i
      omega
    · have hieq : i = ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := Fin.ext (by simp only; omega)
      by_cases h0 : s = 1
      · have := hlast h0 i
        rw [← hieq]
        omega
      · have hnu : i ∉ unitRows X Y := (rowE_range hs hY hr hH hg i).mp ⟨_, hi.symm⟩
        rw [mem_unitRows hr hH hY] at hnu
        have hpos : 0 < i.val := by omega
        have hg1 := hg ⟨i.val - 1, by omega⟩ i (by show i.val = i.val - 1 + 1; omega)
        have hne : X i ≠ Y ⟨i.val - 1, by omega⟩ := fun he => hnu ⟨hpos, he⟩
        have hm : Y i < Y ⟨i.val - 1, by omega⟩ := hY (by rw [Fin.lt_def]; simp; omega)
        have := hr i
        have e : (⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : Fin s) = i := hieq.symm
        rw [e]
        rcases hg1 with h | h
        · exact absurd (by omega) hne
        · omega

variable (X Y) in
/-- The child ribbon's row boundaries, normalized to `P 0 = 0` and extended strictly beyond the
last row. -/
noncomputable def childRibbon (hs : 1 ≤ s) : ℕ → ℤ := fun n =>
  if n ≤ (gapOne X Y).card + 1 then childBoundary X Y hs n - childBoundary X Y hs 0
  else childBoundary X Y hs ((gapOne X Y).card + 1) - childBoundary X Y hs 0 +
    ((n - ((gapOne X Y).card + 1) : ℕ) : ℤ)

theorem childRibbon_zero (hs : 1 ≤ s) : childRibbon X Y hs 0 = 0 := by
  unfold childRibbon; simp

include hs hX hY hr hH hg in
theorem childRibbon_strictMono (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i) :
    StrictMono (childRibbon X Y hs) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold childRibbon
  by_cases h1 : n ≤ (gapOne X Y).card
  · rw [if_pos (by omega), if_pos (by omega)]
    have := childBoundary_lt_succ hs hX hY hr hH hg hlast n h1
    omega
  · by_cases h2 : n = (gapOne X Y).card + 1
    · subst h2
      rw [if_pos le_rfl, if_neg (by omega)]
      simp
    · rw [if_neg (by omega), if_neg (by omega)]
      have : n + 1 - ((gapOne X Y).card + 1) = (n - ((gapOne X Y).card + 1)) + 1 := by omega
      rw [this]; push_cast; omega

include hs hX hY hr hH hg in
/-- **The minimum child, normalized**: `ψ_{c+1}` of the signed numerator is `(-1)^c` times the
determinant of the ribbon with strictly increasing row boundaries `childRibbon`, `P 0 = 0`. -/
theorem psi_boardQ_childRibbon :
    psi ((gapOne X Y).card + 1) (boardQ X Y) =
      (-1) ^ (gapOne X Y).card * ribbonDet (childRibbon X Y hs) ((gapOne X Y).card + 1) := by
  rw [psi_boardQ_child hs hX hY hr hH hg]
  congr 1
  unfold ribbonDet leadDet
  congr 1
  ext a b
  simp only [Matrix.of_apply, ribbonArr, childRibbon]
  rw [if_pos (by have := b.2; omega), if_pos (by have := a.2; omega)]
  congr 1
  ring

end Child

end SkewRibbonPeriod

