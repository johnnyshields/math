-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/NarrowSquareCapAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/NarrowSquareCapAssembly.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/NarrowSquareCapAssembly.lean (dependency closure of the cell admission)
import SkewPeriodComparison.EmptyParentCross
import SkewPeriodComparison.SquareCapNestedChain
import SkewRibbonPeriod.Empty.AreaLaw

/-!
# The narrow square-cap root

Assembly of the literal landed-composition branch of `prop:square-cap-root`:
normalized cross witness, complete end bands, actual nested chain, and the
intrinsic determinant alternative at a maximal-span corner prime.
-/

namespace SkewPeriodComparison.NarrowSquareCapAssembly

open Finset MvPolynomial CornerGluing CornerGluing.MarkedInner
open SkewCornerDescent SkewCornerDescent.Matrix
open SquareCapRoot SquareCapNestedChain
open SkewRibbonPeriod (toCornerMark toCornerMark_isLegal toCornerMark_compose cornerCellSchur_eq)
open OutsideHighRay (BandLattice)

private theorem weighted_cell {D : Diagram} (hD : IsSkew D) :
    (cellSchur D hD).IsWeightedHomogeneous GluingCore.degWeight D.card := by
  rw [cellSchur_eq_gluing]
  exact GluingCore.isWeightedHomogeneous_cellSchur hD

private theorem empty_row_weight {n : ℕ} (U : Profile n) (j : ℕ+) :
    IsWeightedHomogeneous GluingCore.degWeight
      ((emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells) j)
      (U.cells.card * (j : ℕ)) := by
  let η := SkewGluing.emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨SkewGluing.emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have he : toCornerMark η = emptyMarkH U.cells := rfl
  let T := SkewGluing.rowCells 0 (j : ℤ)
  have hTc : SkewGluing.IsConnectedSkew T := SkewGluing.isConnectedSkew_rowCells (by exact_mod_cast j.pos)
  have hTcard : T.card = (j : ℕ) := SkewGluing.card_rowCells (j : ℕ)
  have hTr : SkewGluing.GaugeExample.IsRibbon T := by
    refine ⟨hTc, ?_⟩
    intro x hx hh
    have h1 : x.1 = 0 := (SkewGluing.mem_rowCells.mp hx).1
    have h2 : x.1 + 1 = 0 := (SkewGluing.mem_rowCells.mp hh.2.1).1
    omega
  have hArea := SkewRibbonPeriod.card_compose_empty_ribbon hη.1.1.1 hη.isEmptyMark hTr
  have hRow : horizontalRow j = T := (SkewPeriodComparison.rowCells_eq_horizontalRow (j : ℕ)).symm
  have hC := (emptyMarkH_isLegal U.isConnectedSkew_cells).isConnectedSkew_compose_horizontalRow_all j.pos
  change IsWeightedHomogeneous GluingCore.degWeight
    (cellSchur ((emptyMarkH U.cells).compose (horizontalRow j)) hC.1) _
  have hcard := congrArg Finset.card (toCornerMark_compose η T)
  rw [he, hArea, hTcard, Nat.mul_comm] at hcard
  have hcard' : ((emptyMarkH U.cells).compose (horizontalRow j)).card = U.cells.card * j.val := by
    rw [hRow, hcard]
    rfl
  rw [← hcard']
  exact weighted_cell hC.1

private theorem choose_corner_pivot {n : ℕ} (U : Profile n) (Λ : Lambda) {b : ℕ}
    (hΛ : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = Λ ^ b)
    (hNonribbon : (diagramInterior U.cells).Nonempty) :
    ∃ (D : Diagram) (hD : IsConnectedSkew D) (c : SelectedCoordinate D hD) (r : ℕ),
      0 < r ∧ primeOrder (cellSchur D hD.1) Λ = r ∧
        ∀ C ∈ edgeComponents (diagramInterior U.cells), span C ≤ (c.top : ℕ) := by
  classical
  let I := diagramInterior U.cells
  have hI : (edgeComponents I).Nonempty := by
    obtain ⟨x, hx⟩ := hNonribbon
    have hm := hx
    change x ∈ I at hm
    rw [← biUnion_edgeComponents I, mem_biUnion] at hm
    obtain ⟨D, hD, _⟩ := hm
    exact ⟨D, hD⟩
  obtain ⟨D, hDi, hmax⟩ := exists_max_image (edgeComponents I) span hI
  have hD := isConnectedSkew_component U.isSkew_cells.interior hDi
  obtain ⟨c⟩ := exists_selectedCoordinate hD
  have hd := component_cellSchur_dvd U.isSkew_cells.interior hDi
  rw [hΛ] at hd
  have hp := (irreducible_cellSchur hD).prime
  have hL : Λ ≠ 0 := by
    intro hz
    have hΛ' : Λ ^ b ≠ 0 := hΛ ▸ cellSchur_ne_zero _ _
    by_cases hb : b = 0
    · exact hp.not_isUnit (isUnit_of_dvd_one (by simpa only [hb, pow_zero] using hd))
    · exact hΛ' (by rw [hz, zero_pow hb])
  have hpos : 0 < primeOrder (cellSchur D hD.1) Λ :=
    Nat.pos_of_ne_zero (fun hz => ((primeOrder_eq_zero_iff hp hL).mp hz) (hp.dvd_of_dvd_pow hd))
  refine ⟨D, hD, c, _, hpos, rfl, ?_⟩
  simpa only [c.span_eq] using hmax

/-- The private-cut data read by the intrinsic determinant theorem. The
low and high cuts use the same ordinary attachment direction. -/
def PrivateCuts {n : ℕ} (U : Profile n) (s : ℤ) : Prop :=
  diagLo U.cells s = diagHi U.cells s ∧
  diagLo U.cells (U.xi 0 - s) = diagHi U.cells (U.xi 0 - s) ∧
  diagLo U.cells (s - 1) = diagHi U.cells (s - 1) ∧
  diagLo U.cells (U.xi 0 - s - 1) = diagHi U.cells (U.xi 0 - s - 1) ∧
  ∃ lo prevlo hi prevhi : ℤ × ℤ, lo ∈ U.cells ∧ prevlo ∈ U.cells ∧ hi ∈ U.cells ∧
    prevhi ∈ U.cells ∧ content lo = U.xi 0 - s ∧ content prevlo = U.xi 0 - s - 1 ∧
    content hi = s ∧ content prevhi = s - 1 ∧ (lo.2 = prevlo.2 ↔ hi.2 = prevhi.2)

private theorem end_diagonal_unique {D : Diagram} (hD : IsConnectedSkew D)
    {l : ℤ} (hl : l = minContent D ∨ l = maxContent D) {x y : ℤ × ℤ}
    (hx : x ∈ D) (hy : y ∈ D) (hc : content x = l) (he : content y = l) : x = y := by
  have hshape := isConnectedSkew_iff_diagonal.mp hD
  have hmem : l ∈ contents D := hc ▸ content_mem_contents hx
  have hsingle := hshape.2.2.2.2 l hmem (by
    rcases hl with hl | hl
    · left
      intro hh
      have := minContent_le hh
      omega
    · right
      intro hh
      have := le_maxContent hh
      omega)
  exact private_diagonal_cells_eq hsingle hx hy hc he

private theorem middle_extrema {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    (hLo : ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper) :
    minContent ω.middle = minContent ω.E + ω.width ∧
      maxContent ω.middle = minContent ω.E + ω.period - 1 := by
  let l := minContent ω.E + ω.width
  let u := minContent ω.E + ω.period - 1
  have hn := hω.isNonemptyMark hW
  have hmax := hn.maxContent_E hω.1.1
  have hwq := hω.2.2.1.2
  have hmem {x : ℤ × ℤ} :
      x ∈ ω.middle ↔ x ∈ ω.E ∧ l ≤ content x ∧ content x ≤ u := by
    rw [mem_middle, ← hLo, ← hHi, mem_filter, mem_filter]
    constructor
    · rintro ⟨hx, hlow, hhigh⟩
      have hmin := minContent_le (content_mem_contents hx)
      have hh := le_maxContent (content_mem_contents hx)
      rw [hmax] at hh
      refine ⟨hx, ?_, ?_⟩
      · by_contra! hp; exact hlow ⟨hx, hmin, hp⟩
      · by_contra! hp; exact hhigh ⟨hx, by dsimp [u] at hp; omega, by omega⟩
    · rintro ⟨hx, hl, hu⟩
      exact ⟨hx, fun he => by dsimp [l] at hl; omega,
        fun he => by dsimp [u] at hu; omega⟩
  have hlo : l ∈ contents ω.middle := by
    obtain ⟨x, hx, hcx⟩ := exists_cell_of_connectedSkew hω.1.1 (d := l)
      (by dsimp [l]; omega) (by dsimp [l]; omega)
    exact hcx ▸ content_mem_contents (hmem.mpr ⟨hx, by omega, by dsimp [l, u] at *; omega⟩)
  have hhi : u ∈ contents ω.middle := by
    obtain ⟨x, hx, hcx⟩ := exists_cell_of_connectedSkew hω.1.1 (d := u)
      (by dsimp [u]; omega) (by dsimp [u]; omega)
    exact hcx ▸ content_mem_contents (hmem.mpr ⟨hx, by dsimp [l, u] at *; omega, by omega⟩)
  constructor
  · apply minContent_eq_of hlo
    intro k hk
    obtain ⟨x, hx⟩ := mem_contents_iff.mp hk
    simpa only [content_mk_add] using (hmem.mp hx).2.1
  · apply maxContent_eq_of hhi
    intro k hk
    obtain ⟨x, hx⟩ := mem_contents_iff.mp hk
    simpa only [content_mk_add] using (hmem.mp hx).2.2

private theorem profile_diag_occupied {n : ℕ} (U : Profile n) {i : ℤ}
    (hi : 0 ≤ i ∧ i < U.xi 0) : i ∈ contents U.cells := by
  apply (isConnectedSkew_iff_diagonal.mp U.isConnectedSkew_cells).mem_contents_iff.mpr
  rw [U.minContent_cells, U.maxContent_cells]
  omega

private theorem diag_eq_of_unique {D : Diagram} {k : ℤ} (hk : k ∈ contents D)
    (h : ∀ {x y : ℤ × ℤ}, x ∈ D → y ∈ D → content x = k → content y = k → x = y) :
    diagLo D k = diagHi D k :=
  congrArg Prod.fst (h (diagLo_mem hk) (diagHi_mem hk) (content_mk_add _ _) (content_mk_add _ _))

set_option maxHeartbeats 1500000 in
/-- The two private diagonals and the two adjacent end-mark diagonals
transfer from the actual extreme copies. The ordinary attachment
witnesses determine the two column equalities simultaneously. -/
theorem private_cuts_of_landed_bands {n : ℕ} (U : Profile n) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hOrd : ω.case = .a ∨ ω.case = .b) (hW : ω.W.Nonempty)
    (hV : IsConnectedSkew V) (hcard : V.card = span V) (hm : 0 < span V)
    (z : ℤ × ℤ) (hE : ω.E = translate z ((emptyMarkH U.cells).compose V))
    (hw₀ : 0 < (ω.width : ℤ)) (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper) :
    PrivateCuts U (U.xi 0 - ω.width) := by
  let η := emptyMarkH U.cells
  let q := U.xi 0
  let w := (ω.width : ℤ)
  let s := q - w
  let a := z + η.origin V (outerCell V 0)
  let b := z + η.origin V (outerCell V (span V - 1))
  have hinj : (V : Set (ℤ × ℤ)).InjOn content := Finset.card_image_iff.mp hcard.symm
  have hPlace (i : ℕ) (hi : i < span V) {x : ℤ × ℤ} (hx : x ∈ U.cells) :
      (z + η.origin V (outerCell V i)) + x ∈ ω.E := by
    let a' := η.origin V (outerCell V i)
    have hx' : a' + x ∈ translate a' U.cells :=
      mem_translate.mpr (by simpa only [add_sub_cancel_left] using hx)
    rw [← literal_empty_copy_window U hV.2.1 hinj (outerCell_mem hV hi)] at hx'
    rw [hE, mem_translate]
    convert (mem_filter.mp hx').1 using 1
    abel
  have hloP {x : ℤ × ℤ} (hx : x ∈ U.cells) : a + x ∈ ω.E := hPlace 0 hm hx
  have hhiP {x : ℤ × ℤ} (hx : x ∈ U.cells) : b + x ∈ ω.E := hPlace (span V - 1) (by omega) hx
  obtain ⟨hCapLo, hCapHi⟩ := landed_source_caps U hω hV hcard hm z hE hw hLo hHi
  change ω.W = translate a (U.cells.filter fun x => content x < w) at hCapLo
  change ω.upper = translate b (U.cells.filter fun x => s ≤ content x) at hCapHi
  have hn := hω.isNonemptyMark hW
  have hn' := hn
  obtain ⟨_, hWc, hWE, hUE, hsw, hne, hatt⟩ := hn'
  have hmn := (hn.W_range hω.1.1).2
  have hmax := hn.maxContent_E hω.1.1
  have ha : content a = minContent ω.E := by
    apply le_antisymm
    · have hx := hsw
      rw [hCapLo, mem_translate, mem_filter] at hx
      have he := (U.content_bounds_cells hx.1).1
      rw [MarkedInner.content_sub, content_sw hω.1.1.2.1] at he
      omega
    · have he := minContent_le (content_mem_contents (hloP (sw_mem U.isConnectedSkew_cells.2.1)))
      rw [content_add, content_sw U.isConnectedSkew_cells.2.1, U.minContent_cells, add_zero] at he
      exact he
  have hb : content b + q - 1 = maxContent ω.E := by
    apply le_antisymm
    · have he := le_maxContent (content_mem_contents (hhiP (ne_mem U.isConnectedSkew_cells.2.1)))
      rw [content_add, content_ne U.isConnectedSkew_cells.2.1, U.maxContent_cells] at he
      dsimp only [q]; omega
    · have hx := hne
      rw [hCapHi, mem_translate, mem_filter] at hx
      have he := (U.content_bounds_cells hx.1).2
      rw [MarkedInner.content_sub, content_ne hω.1.1.2.1] at he
      dsimp only [q]; omega
  have hbs : content b + s = minContent ω.E + ω.period := by
    change maxContent ω.E = minContent ω.E + ω.period + w - 1 at hmax
    dsimp only [s]; omega
  have hlo {x : ℤ × ℤ} (hx : x ∈ ω.E) (hc : content x = minContent ω.E + w - 1) : x ∈ ω.W := by
    rw [← hLo, mem_filter]
    exact ⟨hx, by omega, by omega⟩
  have hhi {x : ℤ × ℤ} (hx : x ∈ ω.E) (hc : content x = minContent ω.E + ω.period) :
      x ∈ ω.upper := by
    rw [← hHi, mem_filter]
    exact ⟨hx, by omega, by omega⟩
  have hUconc := isConnectedSkew_translate ω.v hWc
  have hUmn : minContent ω.upper = minContent ω.E + ω.period := by
    change minContent (translate ω.v ω.W) = _
    rw [minContent_translate hW, (hn.W_range hω.1.1).1]
    rfl
  have uniqueLo {x y : ℤ × ℤ} (hx : x ∈ ω.E) (hy : y ∈ ω.E)
      (hc : content x = minContent ω.E + w - 1) (he : content y = minContent ω.E + w - 1) : x = y :=
    end_diagonal_unique hWc (Or.inr hmn.symm) (hlo hx hc) (hlo hy he) hc he
  have uniqueHi {x y : ℤ × ℤ} (hx : x ∈ ω.E) (hy : y ∈ ω.E)
      (hc : content x = minContent ω.E + ω.period) (he : content y = minContent ω.E + ω.period) : x = y :=
    end_diagonal_unique hUconc (Or.inl hUmn.symm) (hhi hx hc) (hhi hy he) hc he
  have hks : s ∈ contents U.cells := profile_diag_occupied U (by dsimp [s, q]; omega)
  have hkw : w ∈ contents U.cells := profile_diag_occupied U (by dsimp [w, q] at *; omega)
  have hksp : s - 1 ∈ contents U.cells := profile_diag_occupied U (by dsimp [s, q]; omega)
  have hkwp : w - 1 ∈ contents U.cells := profile_diag_occupied U (by dsimp [w, q] at *; omega)
  have hiUnique {x y : ℤ × ℤ} (hx : x ∈ U.cells) (hy : y ∈ U.cells)
      (hc : content x = s) (he : content y = s) : x = y := by
    apply add_left_cancel (a := b)
    exact uniqueHi (hhiP hx) (hhiP hy) (by rw [content_add, hc, hbs]) (by rw [content_add, he, hbs])
  have hipUnique {x y : ℤ × ℤ} (hx : x ∈ U.cells) (hy : y ∈ U.cells)
      (hc : content x = s - 1) (he : content y = s - 1) : x = y := by
    apply add_left_cancel (a := b)
    apply hω.private_upper_subsingleton hW (hhiP hx) (hhiP hy)
    · rw [content_add, hc]; omega
    · rw [content_add b y, content_add b x, hc, he]
  have loUnique {x y : ℤ × ℤ} (hx : x ∈ U.cells) (hy : y ∈ U.cells)
      (hc : content x = w) (he : content y = w) : x = y := by
    apply add_left_cancel (a := a)
    apply hω.private_lower_subsingleton hW (hloP hx) (hloP hy)
    · rw [content_add, hc, ha]
    · rw [content_add a y, content_add a x, hc, he]
  have lopUnique {x y : ℤ × ℤ} (hx : x ∈ U.cells) (hy : y ∈ U.cells)
      (hc : content x = w - 1) (he : content y = w - 1) : x = y := by
    apply add_left_cancel (a := a)
    exact uniqueLo (hloP hx) (hloP hy) (by rw [content_add, hc, ha]; omega)
      (by rw [content_add, he, ha]; omega)
  have he : U.xi 0 - s = w := by dsimp [s, q]; omega
  change PrivateCuts U s
  unfold PrivateCuts
  rw [he]
  obtain ⟨lo, hloU, hclo⟩ := exists_cell_of_mem_contents hkw
  obtain ⟨prevlo, hploU, hcplo⟩ := exists_cell_of_mem_contents hkwp
  obtain ⟨hi, hhiU, hchi⟩ := exists_cell_of_mem_contents hks
  obtain ⟨prevhi, hphiU, hcphi⟩ := exists_cell_of_mem_contents hksp
  refine ⟨diag_eq_of_unique hks hiUnique, diag_eq_of_unique hkw loUnique,
    diag_eq_of_unique hksp hipUnique, diag_eq_of_unique hkwp lopUnique,
    lo, prevlo, hi, prevhi, hloU, hploU, hhiU, hphiU, hclo, hcplo, hchi, hcphi, ?_⟩
  obtain ⟨hmidLo, hmidHi⟩ := middle_extrema hω hW hLo hHi
  have cLo : content (a + lo) = minContent ω.E + ω.width := by rw [content_add, hclo, ha]
  have cLop : content (a + prevlo) = minContent ω.E + w - 1 := by rw [content_add, hcplo, ha]; omega
  have cHi : content (b + hi) = minContent ω.E + ω.period := by rw [content_add, hchi, hbs]
  have cHip : content (b + prevhi) = minContent ω.E + ω.period - 1 := by
    rw [content_add, hcphi]; omega
  have lower (x : ℤ × ℤ) (hx : x ∈ ω.middle) (hc : content x = minContent ω.middle) :
      a + lo = x := hω.private_lower_subsingleton hW (hloP hloU) (mem_middle.mp hx).1 cLo
        (hc.trans (hmidLo.trans cLo.symm))
  have upper (x : ℤ × ℤ) (hx : x ∈ ω.middle) (hc : content x = maxContent ω.middle) :
      b + prevhi = x := hω.private_upper_subsingleton hW (hhiP hphiU) (mem_middle.mp hx).1 cHip
        (hc.trans (hmidHi.trans cHip.symm))
  rcases hOrd with hca | hcb
  · obtain ⟨⟨x, hx, hc, hwest⟩, ⟨y, hy, hd, heast⟩⟩ := hatt.1 hca
    have e₁ := congrArg Prod.snd (lower x hx hc)
    have e₂ := congrArg Prod.snd (upper y hy hd)
    simp only [content] at hc hd
    have e₃ := congrArg Prod.snd
      (uniqueLo (hloP hploU) (hWE hwest) cLop (by simp only [content]; omega))
    have e₄ := congrArg Prod.snd
      (uniqueHi (hhiP hhiU) (hUE heast) cHi (by simp only [content]; omega))
    simp only [Prod.snd_add] at e₁ e₂ e₃ e₄
    exact iff_of_false (by omega) (by omega)
  · obtain ⟨⟨x, hx, hc, hsouth⟩, ⟨y, hy, hd, hnorth⟩⟩ := hatt.2.1 hcb
    have e₁ := congrArg Prod.snd (lower x hx hc)
    have e₂ := congrArg Prod.snd (upper y hy hd)
    simp only [content] at hc hd
    have e₃ := congrArg Prod.snd
      (uniqueLo (hloP hploU) (hWE hsouth) cLop (by simp only [content]; omega))
    have e₄ := congrArg Prod.snd
      (uniqueHi (hhiP hhiU) (hUE hnorth) cHi (by simp only [content]; omega))
    simp only [Prod.snd_add] at e₁ e₂ e₃ e₄
    exact iff_of_true (by omega) (by omega)

noncomputable local instance : Algebra ℚ (FractionRing Lambda) := OreLocalization.instAlgebra

private noncomputable abbrev toFraction : Lambda →ₐ[ℚ] FractionRing Lambda :=
  (algebraMap Lambda (FractionRing Lambda)).toRatAlgHom

set_option maxHeartbeats 2000000 in
/-- The strict narrow comparison, after normalization and literal ribbon
landing, yields the intrinsic row or column root. All four cut diagonals
and both attachment directions are read from the landed end bands. -/
theorem narrow_square_cap_root {n a b d v : ℕ} (U : Profile (n + 1))
    {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) (hOrd : ω.IsOrdinary)
    (hW : ω.W.Nonempty)
    {D C V : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hV : IsConnectedSkew V) (hm : 2 ≤ span V) (hRibbon : diagramInterior V = ∅)
    (z₀ : ℤ × ℤ) (hLanding : ω.E = translate z₀ ((emptyMarkH U.cells).compose V))
    (hDis : HasDiscreteInterior D)
    (hInterior : (diagramInterior U.cells).Nonempty)
    (hδ : 0 < d) (hv : 0 < v) (hvb : v + 2 ≤ b) (ha : 0 < a) (hcop₀ : a.Coprime b)
    (hClock : b * ω.period.toNat = a * (SkewGluing.emptyMarkH U.cells).period.toNat)
    (hUspan : span U.cells = b * d) (hWidth : ω.width = v * d)
    (B : BandLattice) (P₀ : ProbeOutsideBoard D (B.t + 1))
    (hGrid : ProbeHighRayRealization.SectionGrid B P₀)
    (hBa : B.a = b) (hBm : B.m = 1) (ht : (diagramInterior D).card = B.t)
    (hPar : SkewGluing.cellSchur (ω.compose D) =
      SkewGluing.cellSchur ((SkewGluing.emptyMarkH U.cells).compose C)) :
    ∃ T : Diagram, IsConnectedSkew T ∧ span T = d ∧
      (emptyMarkH T).IsLegal ∧ 2 ≤ T.card ∧
      (∃ x ∈ T, ∃ y ∈ T, x.1 ≠ y.1 ∧ x.2 ≠ y.2) ∧
      2 ≤ (horizontalRow b).card ∧ 2 ≤ (verticalColumn b).card ∧
      (U.cells = (emptyMarkH T).compose (horizontalRow b) ∨
        U.cells = (emptyMarkH T).compose (verticalColumn b)) := by
  classical
  let ω' := toCornerMark ω
  have hω' : ω'.IsLegal := toCornerMark_isLegal hω
  let η := SkewGluing.emptyMarkH U.cells
  let η' := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨SkewGluing.emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hη' : η'.IsLegal := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hηEq : toCornerMark η = η' := rfl
  have hD := P₀.connected
  have hb : 2 ≤ b := by omega
  have ht₀ : 0 < (diagramInterior D).card := ht.symm ▸ B.t_pos
  have hD₂ : 2 ≤ D.card := by
    have h := card_eq_span_add_interior hD.1
    have hp : 0 < span D := card_pos.mpr (hD.2.1.image _)
    omega
  let k := ∑ i ∈ range (B.t + 1), B.k i
  have hk : B.t + 1 ≤ k := by
    simpa [k] using (Finset.sum_le_sum (s := range (B.t + 1))
      (f := fun _ => 1) (g := B.k) (fun i _ => B.k_pos i))
  have htk : 2 * (diagramInterior D).card ≤ b * k := by
    rw [ht]
    have h := Nat.mul_le_mul_right k hb
    omega
  have hSpanD : span D = 1 + b * k := by
    have h := OrdinaryNarrowFinish.source_span_on_grid B P₀
      (OutsideDeterminant.heightTwo_of_discrete P₀.translation P₀.diagram_eq hDis) hGrid
    change SkewGluing.span D = 1 + b * k
    simpa only [BandLattice.span, BandLattice.sink, BandLattice.source, hBa, hBm, k] using h
  have hωOrd : ω'.case = .a ∨ ω'.case = .b := by
    have hc : ω.case = .a ∨ ω.case = .b := by
      cases h : ω.case <;> simp_all [SkewGluing.MarkedInner.IsOrdinary, SkewGluing.AttachCase.IsMixed]
    rcases hc with h | h
    · left; simp [ω', toCornerMark, SkewRibbonPeriod.toCornerCase, h]
    · right; simp [ω', toCornerMark, SkewRibbonPeriod.toCornerCase, h]
  have hIn : SkewGluing.cellSchur ω.E = SkewGluing.cellSchur (η.compose V) := by
    have hηV : η'.compose V = η.compose V := toCornerMark_compose η V
    rw [hLanding]
    change SkewGluing.cellSchur (SkewGluing.translate z₀ (η'.compose V)) = _
    rw [SkewGluing.cellSchur_translate, hηV]
  have hPar' : cellSchur (ω'.compose D) (hω'.connected_compose hD).1 =
      cellSchur (η'.compose C) (hη'.connected_compose hC).1 := by
    rw [cornerCellSchur_eq, cornerCellSchur_eq,
      show ω'.compose D = ω.compose D from toCornerMark_compose _ _,
      show η'.compose C = η.compose C by rw [← hηEq, toCornerMark_compose]]
    exact hPar
  have hw : ω.width < span U.cells := by
    rw [hWidth, hUspan]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hδ
  have hw₀ : 0 < ω.width := by rw [hWidth]; exact Nat.mul_pos hv hδ
  have hq : U.xi 0 = (b : ℤ) * d := by
    rw [← U.topVar_coe, ← U.span_cells_eq_topVar]
    exact_mod_cast hUspan
  have hwidthZ : (ω.width : ℤ) = (v : ℤ) * d := by exact_mod_cast hWidth
  have hwZ : (ω.width : ℤ) < U.xi 0 := by
    rw [← U.topVar_coe, ← U.span_cells_eq_topVar]
    exact_mod_cast hw
  have hp := hω.period_pos
  have hq' := hη.1.period_pos
  have hqCast : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hq'.le
  have hClockZ : (b : ℤ) * ω.period = (a : ℤ) * η.period := by
    have e := congrArg (fun n : ℕ => (n : ℤ)) hClock
    change ((b * ω.period.toNat : ℕ) : ℤ) = ((a * η.period.toNat : ℕ) : ℤ) at e
    rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hp.le, hqCast] at e
    exact e
  have hEtaSpan : η.period = (b : ℤ) * d := by
    have e : (span U.cells : ℤ) = η.period := hη.span_eq
    rw [U.span_cells_eq_topVar, U.topVar_coe, hq] at e
    exact e.symm
  have hSourcePeriod : ω.period = (a : ℤ) * d := by
    apply mul_left_cancel₀ (show (b : ℤ) ≠ 0 by exact_mod_cast (show b ≠ 0 by omega))
    rw [hClockZ, hEtaSpan]
    ring
  have hEtaWidth : (η.width : ℤ) = 0 := hη.width_zero
  have hInnerSpan := SkewGluing.MarkedInner.span_compose hV hη.1
  rw [hEtaWidth, add_zero] at hInnerSpan
  have hSourceSpan := hω.1.span_eq
  have hEspan := SkewGluing.span_eq_of_cellSchur_eq hω.1.1 (hη.1.isConnectedSkew_compose hV) hIn
  rw [hEspan, hInnerSpan] at hSourceSpan
  have hRelation : a + v = b * span V := by
    change a + v = b * SkewGluing.span V
    apply Nat.cast_injective (R := ℤ)
    apply mul_right_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hδ.ne')
    rw [hEtaSpan, hSourcePeriod, hwidthZ] at hSourceSpan
    push_cast
    linear_combination -hSourceSpan
  have hcop : b.Coprime v := by
    have hgb := Nat.gcd_dvd_left b v
    have hgv := Nat.gcd_dvd_right b v
    have h₁ : b.gcd v ∣ a + v := by rw [hRelation]; exact dvd_mul_of_dvd_left hgb _
    have hga : b.gcd v ∣ a := (Nat.dvd_add_iff_left hgv).mpr h₁
    exact Nat.dvd_one.mp (hcop₀.gcd_eq_one ▸ Nat.dvd_gcd hga hgb)
  have hSpanC : span C = span V + a * k := by
    have hpa := SkewGluing.MarkedInner.span_compose hD hω
    have hca := SkewGluing.MarkedInner.span_compose hC hη.1
    rw [hEtaWidth, add_zero] at hca
    have hParSpan := SkewGluing.span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
      (hη.1.isConnectedSkew_compose hC) hPar
    have hSpanD' : SkewGluing.span D = 1 + b * k := hSpanD
    rw [hParSpan, hca, hSpanD'] at hpa
    change SkewGluing.span C = SkewGluing.span V + a * k
    apply Nat.cast_injective (R := ℤ)
    apply mul_right_cancel₀ hq'.ne'
    push_cast at hpa ⊢
    calc
      _ = (SkewGluing.span V : ℤ) * η.period + (k : ℤ) * ((b : ℤ) * ω.period) := by
        linear_combination hpa - hSourceSpan
      _ = _ := by rw [hClockZ]; ring
  obtain ⟨F, G, hG, hCross⟩ :=
    EmptyParentCross.normalized_cross_of_sections U hω hOrd hw₀ hw hC hC₂ hV hm hRibbon hIn
      hDis hb ha hClock B P₀ hGrid hBa hBm ht hPar
  obtain ⟨_, hLo, hHi, hΘ, hB, Λ, hKU, hHat⟩ :=
    EmptyParentBands.narrow_landed_parent_bands U hω' hωOrd hW hD hC hD₂ hC₂ hDis hV hm hRibbon
      z₀ hLanding (by omega : v < b) hcop.symm hRelation hUspan hWidth hSpanD hSpanC ht₀ htk
      hPar' F G hG hCross
  have hcard : V.card = span V := by
    rw [card_eq_span_add_interior hV.1, hRibbon, card_empty, add_zero]
  obtain ⟨hstep, hwindow, P, E, hStart, hTerminal, hFrames, hEdges, hHcount, hZcount, hBcount⟩ :=
    nested_source_frames U hω' hV hcard hm z₀ hLanding hwZ hLo hHi b
  let step := overlapStep U V ω'
  let s := U.xi 0 - ω.width
  let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
  let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
  let J := (b + 1) * span V - v
  have hJ : J + v = (b + 1) * span V := by
    have h := Nat.le_mul_of_pos_right (b + 1) (show 0 < span V by omega)
    dsimp [J]
    omega
  have hCounts : h + z = (b + 1) * (span V - 1) := by
    dsimp only [h, z]
    rw [← Nat.mul_add, outer_edge_counts_add]
  have hLength : J + v = h + z + b + 1 := by
    rw [hJ, hCounts]
    have h := Nat.mul_sub (b + 1) (span V) 1
    have h' := Nat.le_mul_of_pos_right (b + 1) (show 0 < span V by omega)
    rw [Nat.mul_one] at h
    omega
  have hWin : U.cells.filter (fun y => s ≤ content y ∧ content y < U.xi 0) =
      translate step (U.cells.filter fun y => 0 ≤ content y ∧ content y < U.xi 0 - s) := by
    have he : U.xi 0 - s = (ω.width : ℤ) := by dsimp [s]; omega
    rwa [he]
  have hWcap := (landed_source_caps U hω' hV hcard (by omega) z₀ hLanding hwZ hLo hHi).1
  let e₁ := z₀ + (emptyMarkH U.cells).origin V (outerCell V 0)
  have hWconn := (hω'.isNonemptyMark hW).2.1
  obtain ⟨w, W, y₀, hWprof⟩ := hWconn.exists_profile_cells
  let y := y₀ - e₁
  have hWwin : translate y W.cells =
      U.cells.filter (fun y => 0 ≤ content y ∧ content y < U.xi 0 - s) := by
    have he := congrArg (CornerGluing.translate (-e₁)) (hWprof.symm.trans hWcap)
    rw [CornerGluing.translate_translate, CornerGluing.translate_translate, neg_add_cancel,
      CornerGluing.translate_zero] at he
    rw [show -e₁ + y₀ = y by dsimp [y]; abel] at he
    change translate y W.cells = U.cells.filter (fun u => content u < (ω.width : ℤ)) at he
    rw [show U.xi 0 - s = (ω.width : ℤ) by dsimp [s]; omega]
    refine he.trans ?_
    ext u
    simp only [mem_filter]
    have hz (hu : u ∈ U.cells) := (U.content_bounds_cells hu).1
    exact ⟨fun hu => ⟨hu.1, hz hu.1, hu.2⟩, fun hu => ⟨hu.1, hu.2.2⟩⟩
  have hseam : nestedEdge V (span V - 1) = .overlap := by
    rw [nestedEdge, Nat.mod_eq_of_lt (show span V - 1 < span V by omega),
      ite_eq_left (show span V - 1 + 1 = span V by omega)]
  have hseam_lt : span V - 1 < h + z + b := by
    rw [hCounts]
    have h := Nat.le_mul_of_pos_left (span V - 1) (show 0 < b + 1 by omega)
    omega
  obtain ⟨x, hx⟩ := hEdges (span V - 1) hseam_lt
  rw [hseam] at hx
  let A := (E (span V - 1)).2
  have hA : U.cells ∪ translate step U.cells = translate x A.cells := hx
  obtain ⟨h₀, H, z', hH⟩ := (originalHorizontalClosure_connected U).exists_profile_cells
  have hWminor : cellSchur (diagramInterior W.cells) W.isSkew_cells.interior = Λ ^ v := by
    have he : diagramInterior ω.W = translate y₀ (diagramInterior W.cells) :=
      (congrArg diagramInterior hWprof).trans (CornerGluing.interior_translate _ _)
    have hWc := cellSchur_congr he (hω'.isSkew_mark hW).interior
      (isSkew_translate _ W.isSkew_cells.interior)
    rw [cellSchur_translate] at hWc
    exact hWc.symm.trans (hB.symm.trans hHat)
  obtain ⟨T, hT, c, r, hr, hp, hmax⟩ := choose_corner_pivot U Λ hKU hInterior
  have hKU' : _ = Λ ^ b := U.minorDet_eq_interiorSchur.trans hKU
  have hKW' : _ = Λ ^ v := W.minorDet_eq_interiorSchur.trans hWminor
  have hs : s = ((b - v : ℕ) : ℤ) * d := by
    dsimp only [s]
    rw [hq, hwidthZ, Nat.cast_sub (by omega : v ≤ b)]
    ring
  let S := ω'.compose (horizontalRow (b + 1))
  have hSc := hω'.isConnectedSkew_compose_horizontalRow_all (show 1 ≤ b + 1 by omega)
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  have hEinner := EmptyParentBands.source_inner_corner_of_landing U hω' hV
    (hm.trans card_image_le) hRibbon z₀ hLanding
  have hSκ : cellSchur (diagramInterior S) hSc.1.interior = K ^ J :=
    square_probe_corner hω' Λ K (by omega : v ≤ (b + 1) * span V) hKU hHat hΘ hEinner
  have hSspan : span S = span U.cells * J :=
    EmptyParentBands.source_probe_span U hω' hV z₀ hLanding hUspan hWidth hJ
  have hSarea : S.card = U.cells.card * J := by
    have hh := (weighted_cell U.isSkew_cells.interior).pow J
    rw [← hSκ] at hh
    have he := IsWeightedHomogeneous.inj_right (cellSchur_ne_zero _ _)
      (weighted_cell hSc.1.interior) hh
    have he' : (diagramInterior S).card = J * (diagramInterior U.cells).card := he
    rw [card_eq_span_add_interior hSc.1, hSspan, he',
      card_eq_span_add_interior U.isSkew_cells]
    ring
  have hGrade : (diagramInterior U.cells).card < U.cells.card := by
    have hh := card_eq_span_add_interior U.isSkew_cells
    have hpos : 0 < span U.cells := card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
    omega
  have hSgrade : (ω'.rowSchur hω' ⟨b + 1, by omega⟩).IsWeightedHomogeneous
      GluingCore.degWeight (U.cells.card * J) := by
    rw [← hSarea]
    exact weighted_cell hSc.1
  have hx' : let β := η'.rowSchur hη'
      normalizedRowEval β K G * toFraction (ω'.rowSchur hω' ⟨b + 1, by omega⟩) =
        toFraction K ^ J * normalizedRowEval β K F := by
    dsimp only []
    change normalizedRowEval (η'.rowSchur hη') K G * toFraction (cellSchur S hSc.1) =
      toFraction K ^ J * normalizedRowEval (η'.rowSchur hη') K F
    change normalizedRowEval (η'.rowSchur hη') K G * toFraction (cellSchur S hSc.1) =
      toFraction (cellSchur (diagramInterior S) hSc.1.interior) *
        normalizedRowEval (η'.rowSchur hη') K F at hCross
    rw [hSκ, map_pow] at hCross
    exact hCross
  have hCuts := private_cuts_of_landed_bands U hω' hωOrd hW hV hcard (by omega)
    z₀ hLanding (by exact_mod_cast hw₀) hwZ hLo hHi
  obtain ⟨hcHi, hcLo, hpHi, hpLo, lo, prevlo, hi, prevhi, hlo, hplo, hhi, hphi,
    hclo, hcplo, hchi, hcphi, hDir⟩ := hCuts
  simpa only [Int.toNat_natCast] using
    (square_cap_root_of_frames_and_preimage c U W A H s d step x y z'
      (by exact_mod_cast hδ) hstep hWin hWwin hA hH hcHi hcLo hpHi hpLo hmax Λ hv hvb hr hcop hp
      hKU' hKW' hq hs lo prevlo hi prevhi hlo hplo hhi hphi hclo hcplo hchi hcphi hDir
      hω' hGrade F G hG (empty_row_weight U) (weighted_cell U.isSkew_cells.interior) hSgrade hx'
      P E hStart hTerminal hLength hFrames (nestedEdge V) hEdges hHcount hZcount hBcount)

end SkewPeriodComparison.NarrowSquareCapAssembly
