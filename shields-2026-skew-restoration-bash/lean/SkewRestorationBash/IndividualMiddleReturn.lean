/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.IndividualMiddle
import SkewAreaInduction.AnchorCondensation
import CornerGluing.InteriorCofactor
import SkewRibbonPeriod.Empty.ExitCases
import SkewRibbonPeriod.Aligned.Lift.BlockUnit

/-!
# Literal return of the saturated middle

The determinant determines the unordered connected whole functions, not their
positions. For the one filled component and repeated tile gates of
`a25mixed:middle-return`, each connected whole is self-turning and the disjoint
closed label intervals exhaust the physical middle. Equal-length exact interval
covers then determine the positions, and the original closed flags on each
component determine the two complete middle lists.
-/

open scoped BigOperators

namespace SkewRestorationBash

open SkewGluing
open SkewCofactorIndependence (betaBoard)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewRibbonPeriod (betaX betaY)
open SkewCornerDescent.Matrix

/-- The flags of a complete weak board confined to the open physical band. -/
structure BoardOnMiddle {r : ℕ} (B : WeakCap r) (p w : ℕ) : Prop where
  period_pos : 0 < p
  row_lt : ∀ i, B.X i < (p : ℤ)
  col_gt : ∀ i, (w : ℤ) < B.Y i

private def boundedMiddle {r p w : ℕ} (B : WeakCap r) (h : BoardOnMiddle B p w) :
    BoundedWeakCap p r := ⟨B.X, B.Y, B.X_anti, B.Y_anti, h.row_lt, B.Y_pos, B.Y_le⟩

/-- The actual profile obtained by inserting the exterior row at `p` and column
zero. This does not alter any label of the weak board. -/
def middleCompletion {r p w : ℕ} {B : WeakCap r} (h : BoardOnMiddle B p w) : Profile r :=
  (boundedMiddle B h).profile h.period_pos

private theorem middle_completion_lists {r p w : ℕ} {B : WeakCap r} (h : BoardOnMiddle B p w) :
    (middleCompletion h).xi = Fin.cases (p : ℤ) B.X ∧
      (middleCompletion h).zeta = Fin.lastCases 0 B.Y := by
  constructor
  · change (Profile.equivBetaPair ((boundedMiddle B h).profile h.period_pos)).xi = _
    rw [BoundedWeakCap.profile, Equiv.apply_symm_apply]
    rfl
  · change (Profile.equivBetaPair ((boundedMiddle B h).profile h.period_pos)).zeta = _
    rw [BoundedWeakCap.profile, Equiv.apply_symm_apply]
    rfl

/-- The actual positive strict components of a weak board. Isolated scalar
units have no cells, and are instead counted by `strictUnitSlots`. -/
noncomputable def middlePositiveComponents {r p w : ℕ} {B : WeakCap r}
    (h : BoardOnMiddle B p w) : Finset Diagram :=
  edgeComponents (SkewRibbonPeriod.interior (middleCompletion h).cells)

private theorem middle_component_connected {r p w : ℕ} {B : WeakCap r}
    {h : BoardOnMiddle B p w} {D : Diagram} (hD : D ∈ middlePositiveComponents h) :
    IsConnectedSkew D :=
  isConnectedSkew_component (CornerGluing.IsSkew.interior (middleCompletion h).isSkew_cells) hD

/-- The complete weak determinant factors into the actual connected positive
components. No count of scalar units is inferred from this product. -/
theorem weak_middle_det_product {r p w : ℕ} {B : WeakCap r} (h : BoardOnMiddle B p w) :
    B.detA = ∏ D ∈ middlePositiveComponents h, cellSchur D := by
  let P := middleCompletion h
  let Q := SkewRibbonPeriod.toCornerProfile P
  obtain ⟨hx, hy⟩ := middle_completion_lists h
  have hX (i : Fin r) : Q.xi i.succ = B.X i := by
    change P.xi i.succ = B.X i
    rw [hx]
    change Fin.cases (p : ℤ) B.X i.succ = B.X i
    rw [Fin.cases_succ]
  have hY (i : Fin r) : Q.zeta i.castSucc = B.Y i := by
    change P.zeta i.castSucc = B.Y i
    rw [hy]
    change Fin.lastCases 0 B.Y i.castSucc = B.Y i
    rw [Fin.lastCases_castSucc]
  have he : B.detA = CornerGluing.betaDet (fun i : Fin r => Q.xi i.succ)
      (fun i : Fin r => Q.zeta i.castSucc) := by
    rw [show (fun i : Fin r => Q.xi i.succ) = B.X from funext hX,
      show (fun i : Fin r => Q.zeta i.castSucc) = B.Y from funext hY]
    unfold WeakCap.detA betaBoard CornerGluing.betaDet
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change SkewCofactorIndependence.complete (B.X i - B.Y j) =
      CornerGluing.hh (B.X i - B.Y j)
    exact SkewRibbonRecognition.Endpoints.complete_eq_hh _
  have hsk : IsSkew (SkewRibbonPeriod.interior P.cells) :=
    CornerGluing.IsSkew.interior P.isSkew_cells
  rw [he, Q.minorDet_eq_interiorSchur]
  have hi := SkewRibbonPeriod.cellSchur_eq_corner_skew (D := SkewRibbonPeriod.interior P.cells) hsk
  change cellSchur (SkewRibbonPeriod.interior P.cells) =
    CornerGluing.cellSchur (CornerGluing.diagramInterior Q.cells) _ at hi
  rw [← hi, cellSchur_eq_prod hsk]
  exact Finset.prod_congr rfl fun D hD =>
    (cellSchur_of_isConnectedSkew (middle_component_connected (h := h) hD)).symm

private theorem prime_mem_multiset_product {f : Lambda} (hf : Prime f) {s : Multiset Diagram}
    (h : f ∣ (s.map cellSchur).prod) : ∃ D ∈ s, f ∣ cellSchur D := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    exact (hf.not_dvd_one h).elim
  | cons D s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    rcases hf.dvd_or_dvd h with h | h
    · exact ⟨D, Multiset.mem_cons_self _ _, h⟩
    · obtain ⟨W, hw, hd⟩ := ih h
      exact ⟨W, Multiset.mem_cons_of_mem hw, hd⟩

private theorem connected_associate_eq {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (h : cellSchur A ∣ cellSchur B) : cellSchur A = cellSchur B := by
  obtain ⟨a, ha⟩ := SkewRibbonPeriod.leadC_cellSchur hA
  obtain ⟨b, hb⟩ := SkewRibbonPeriod.leadC_cellSchur hB
  have hpa := (SkewRibbonPeriod.irreducible_cellSchur_connected hA).prime
  have hpb := (SkewRibbonPeriod.irreducible_cellSchur_connected hB).prime
  exact SkewRibbonPeriod.eq_of_associated_of_leadC ha hb (hpa.associated_of_dvd hpb h)

private theorem connected_multiset_of_product {s t : Multiset Diagram}
    (hs : ∀ D ∈ s, IsConnectedSkew D) (ht : ∀ D ∈ t, IsConnectedSkew D)
    (h : (s.map cellSchur).prod = (t.map cellSchur).prod) :
    s.map cellSchur = t.map cellSchur := by
  classical
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    induction t using Multiset.induction_on with
    | empty => rfl
    | cons D t _ =>
      have hD := ht D (Multiset.mem_cons_self _ _)
      have hP := (SkewRibbonPeriod.irreducible_cellSchur_connected hD).prime
      have hd : cellSchur D ∣ ((D ::ₘ t).map cellSchur).prod := by
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact dvd_mul_right _ _
      rw [← h, Multiset.map_zero, Multiset.prod_zero] at hd
      exact (hP.not_dvd_one hd).elim
  | cons A s ih =>
    have hA := hs A (Multiset.mem_cons_self _ _)
    have hP := (SkewRibbonPeriod.irreducible_cellSchur_connected hA).prime
    have hd : cellSchur A ∣ (t.map cellSchur).prod := by
      rw [← h, Multiset.map_cons, Multiset.prod_cons]
      exact dvd_mul_right _ _
    obtain ⟨B, hBt, hAB⟩ := prime_mem_multiset_product hP hd
    have hB := ht B hBt
    have he := connected_associate_eq hA hB hAB
    have hremove : B ::ₘ t.erase B = t := Multiset.cons_erase hBt
    have htail : (s.map cellSchur).prod = ((t.erase B).map cellSchur).prod := by
      rw [← hremove, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.prod_cons, ← he] at h
      exact mul_left_cancel₀ hP.ne_zero h
    have hrest := ih (fun D hD => hs D (Multiset.mem_cons_of_mem hD))
      (fun D hD => ht D ((Multiset.erase_subset B t) hD)) htail
    rw [← hremove, Multiset.map_cons, Multiset.map_cons, he, hrest]

/-- The connected-whole part of `a25mixed:individual-middle`, retaining every
occurrence even if its whole is repeated. This is an unordered inventory. -/
theorem middle_connected_wholes_of_det {r s p w : ℕ} {A : WeakCap r} {B : WeakCap s}
    (hA : BoardOnMiddle A p w) (hB : BoardOnMiddle B p w) (h : A.detA = B.detA) :
    (middlePositiveComponents hA).val.map cellSchur =
      (middlePositiveComponents hB).val.map cellSchur := by
  have hp := (weak_middle_det_product hA).symm.trans (h.trans (weak_middle_det_product hB))
  exact connected_multiset_of_product
    (fun _ hD => middle_component_connected (h := hA) hD)
    (fun _ hD => middle_component_connected (h := hB) hD) hp

/-- The closed label interval includes the true initial column and terminal row. -/
noncomputable def closedComponentSeats (D : Diagram) : Finset ℤ :=
  Finset.Icc (minContent D) (minContent D + (span D : ℤ))

private theorem interior_block_minimum {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n)
    (hi : P.zeta i.castSucc < P.xi i.succ) :
    minContent (interiorBlockCells P i) = P.zeta (interiorBlockLast P i).castSucc := by
  let e := interiorBlockLast P i
  have he := (mem_interiorBlockFiber P i e).mp (interiorBlockLast_mem P i)
  have hne := interior_block_row_nonempty P hi he
  let z : ℤ × ℤ := (e.val, P.zeta e.castSucc + e.val)
  have hz : z ∈ interiorBlockCells P i :=
    (mem_interiorBlockCells P i _ _).mpr ⟨e, he, rfl, le_rfl, add_lt_add_left hne _⟩
  apply minContent_eq_of
  · have h := content_mem_contents hz
    change (P.zeta e.castSucc + (e.val : ℤ) - e.val) ∈ _ at h
    simpa only [add_sub_cancel_right] using h
  · intro k hk
    obtain ⟨⟨a, b⟩, hab, hkc⟩ := Finset.mem_image.mp hk
    obtain ⟨j, hj, hra, hlo, _⟩ := (mem_interiorBlockCells P i a b).mp hab
    have hje := ((mem_interiorBlockFiber_iff P i j).mp
      ((mem_interiorBlockFiber P i j).mpr hj)).2
    have hzeta := P.zeta_strictAnti.antitone (show j.castSucc ≤ e.castSucc from hje)
    change b - a = k at hkc
    change P.zeta e.castSucc ≤ k
    omega

private theorem component_seats_and_flags {r p w : ℕ} {B : WeakCap r}
    (h : BoardOnMiddle B p w) {D : Diagram} (hD : D ∈ middlePositiveComponents h) :
    closedComponentSeats D ⊆ Finset.Ioo (w : ℤ) p ∧
      ∀ k ∈ closedComponentSeats D,
        (k ∈ betaX (middleCompletion h).cells ↔ k - minContent D ∈ betaX D) ∧
        (k ∈ betaY (middleCompletion h).cells ↔ k - minContent D ∈ betaY D) := by
  let P := middleCompletion h
  let Q := SkewRibbonPeriod.toCornerProfile P
  obtain ⟨i, hi, rfl⟩ := (interior_components_eq_blocks Q D).mp hD
  let s := interiorBlockFirst Q i
  let e := interiorBlockLast Q i
  have hlo : minContent (interiorBlockCells Q i) = P.zeta e.castSucc :=
    interior_block_minimum Q i hi
  have hrow : (w : ℤ) < P.zeta e.castSucc := by
    rw [(middle_completion_lists h).2]
    change (w : ℤ) < Fin.lastCases 0 B.Y e.castSucc
    rw [Fin.lastCases_castSucc]
    exact h.col_gt e
  have hcol : P.xi s.succ < (p : ℤ) := by
    rw [(middle_completion_lists h).1]
    change Fin.cases (p : ℤ) B.X s.succ < (p : ℤ)
    rw [Fin.cases_succ]
    exact h.row_lt s
  obtain ⟨hspan, hatlas⟩ := SkewAreaInduction.interior_component_closed_flags P i hi
  change (span (interiorBlockCells Q i) : ℤ) = P.xi s.succ - P.zeta e.castSucc at hspan
  have hseats : closedComponentSeats (interiorBlockCells Q i) =
      Finset.Icc (P.zeta e.castSucc) (P.xi s.succ) := by
    unfold closedComponentSeats
    rw [hlo, hspan, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [hseats]
    intro k hk
    obtain ⟨hlo', hhi'⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Ioo.mpr ⟨hrow.trans_le hlo', hhi'.trans_lt hcol⟩
  · rw [hseats, hlo]
    intro k hk
    exact hatlas k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

private theorem component_seats_before {D A B : Diagram} (hD : IsSkew D)
    (hA : A ∈ edgeComponents D) (hB : B ∈ edgeComponents D) (hne : A ≠ B)
    (hab : minContent A ≤ minContent B) :
    minContent A + (span A : ℤ) < minContent B := by
  have ha := isConnectedSkew_component hD hA
  have hb := isConnectedSkew_component hD hB
  have hAs := span_eq_of_isConnectedSkew ha
  have hAends : minContent A ≤ maxContent A := minContent_le (maxContent_mem ha.2.1)
  by_contra! h
  let q := max (minContent A) (minContent B - 1)
  have hq₁ : minContent A ≤ q := le_max_left _ _
  have hq₂ : q ≤ maxContent A := max_le hAends (by omega)
  have hqB : q ≤ minContent B := max_le hab (by omega)
  have hqNear : minContent B - 1 ≤ q := le_max_right _ _
  have hq : q ∈ contents A :=
    (isConnectedSkew_iff_diagonal.mp ha).mem_contents_iff.mpr ⟨hq₁, hq₂⟩
  obtain ⟨a, hax, hea⟩ := Finset.mem_image.mp hq
  obtain ⟨b, hbx, heb⟩ := Finset.mem_image.mp (minContent_mem hb.2.1)
  rcases Plan.two_le_content_of_components hD hA hB hne hax hbx with hne' | hne' <;> omega

private theorem component_seats_disjoint {D A B : Diagram} (hD : IsSkew D)
    (hA : A ∈ edgeComponents D) (hB : B ∈ edgeComponents D) (hne : A ≠ B) :
    Disjoint (closedComponentSeats A) (closedComponentSeats B) := by
  apply Finset.disjoint_left.mpr
  intro z ha hb
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  rcases le_total (minContent A) (minContent B) with hr | hr
  · have e := component_seats_before hD hA hB hne hr
    omega
  · have e := component_seats_before hD hB hA hne.symm hr
    omega

private theorem middle_seats_disjoint {r p w : ℕ} {A : WeakCap r} (ha : BoardOnMiddle A p w)
    {S T : Diagram} (hS : S ∈ middlePositiveComponents ha)
    (hT : T ∈ middlePositiveComponents ha) (hST : S ≠ T) :
    Disjoint (closedComponentSeats S) (closedComponentSeats T) :=
  component_seats_disjoint (CornerGluing.IsSkew.interior (middleCompletion ha).isSkew_cells)
    hS hT hST

private theorem middle_cover_subset {r p w : ℕ} {B : WeakCap r} (h : BoardOnMiddle B p w) :
    (middlePositiveComponents h).biUnion closedComponentSeats ⊆ Finset.Ioo (w : ℤ) p := by
  intro k hk
  obtain ⟨D, hD, hdk⟩ := Finset.mem_biUnion.mp hk
  exact (component_seats_and_flags h hD).1 hdk

private theorem middle_cover_card {r p w : ℕ} {B : WeakCap r} (h : BoardOnMiddle B p w)
    (m : ℕ) (hs : ∀ T ∈ middlePositiveComponents h, span T = m) :
    ((middlePositiveComponents h).biUnion closedComponentSeats).card =
      (middlePositiveComponents h).card * (m + 1) := by
  classical
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _ ∈ middlePositiveComponents h, (m + 1) := by
        apply Finset.sum_congr rfl
        intro T hT
        unfold closedComponentSeats
        rw [Int.card_Icc, hs T hT]
        omega
      _ = _ := by simp
  · intro S hS T hT hST
    exact middle_seats_disjoint h hS hT hST

private noncomputable def coverStarts (s : Finset Diagram) : Finset ℤ := s.image minContent

private theorem starts_cover_iff {s : Finset Diagram} {m : ℕ}
    (hs : ∀ T ∈ s, span T = m) :
    (coverStarts s).biUnion (fun t => Finset.Icc t (t + (m : ℤ))) =
      s.biUnion closedComponentSeats := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, htx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_biUnion.mpr ⟨T, hT, by simpa only [closedComponentSeats, hs T hT] using htx⟩
  · intro hx
    obtain ⟨T, hT, htx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨minContent T, Finset.mem_image_of_mem _ hT,
      by simpa only [closedComponentSeats, hs T hT] using htx⟩

private theorem start_intervals_disjoint {r p w : ℕ} {B : WeakCap r} (h : BoardOnMiddle B p w)
    {m : ℕ} (hs : ∀ T ∈ middlePositiveComponents h, span T = m)
    {a b : ℤ} (ha : a ∈ coverStarts (middlePositiveComponents h))
    (hb : b ∈ coverStarts (middlePositiveComponents h)) (hne : a ≠ b) :
    Disjoint (Finset.Icc a (a + (m : ℤ))) (Finset.Icc b (b + (m : ℤ))) := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
  have hab : A ≠ B := fun he => hne (congrArg minContent he)
  simpa only [closedComponentSeats, hs A hA, hs B hB] using
    middle_seats_disjoint h hA hB hab

private theorem cover_minimum_difference_impossible {A B J : Finset ℤ} {m : ℕ} {k : ℤ}
    (hA₀ : k ∈ A) (hB₀ : k ∉ B)
    (hsmall : ∀ a < k, a ∈ B → a ∈ A)
    (hAdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (Finset.Icc a (a + (m : ℤ))) (Finset.Icc b (b + (m : ℤ))))
    (hA : A.biUnion (fun a => Finset.Icc a (a + (m : ℤ))) = J)
    (hB : B.biUnion (fun a => Finset.Icc a (a + (m : ℤ))) = J) : False := by
  have hself : k ∈ Finset.Icc k (k + (m : ℤ)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hJ : k ∈ J := by
    rw [← hA]
    exact Finset.mem_biUnion.mpr ⟨k, hA₀, hself⟩
  have hKB : k ∈ B.biUnion (fun a => Finset.Icc a (a + (m : ℤ))) := by
    rwa [hB]
  obtain ⟨a, haB, hak⟩ := Finset.mem_biUnion.mp hKB
  have halt : a < k := lt_of_le_of_ne (Finset.mem_Icc.mp hak).1
    (fun he => hB₀ (he ▸ haB))
  exact Finset.disjoint_left.mp
    (hAdisj a (hsmall a halt haB) k hA₀ halt.ne) hak hself

private theorem exact_cover_start_eq {A B J : Finset ℤ} {m : ℕ}
    (hAdisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (Finset.Icc a (a + (m : ℤ))) (Finset.Icc b (b + (m : ℤ))))
    (hBdisj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      Disjoint (Finset.Icc a (a + (m : ℤ))) (Finset.Icc b (b + (m : ℤ))))
    (hA : A.biUnion (fun a => Finset.Icc a (a + (m : ℤ))) = J)
    (hB : B.biUnion (fun a => Finset.Icc a (a + (m : ℤ))) = J) : A = B := by
  classical
  by_contra hne
  let D := (A \ B) ∪ (B \ A)
  have hD : D.Nonempty := by
    by_contra hn
    exact hne (Finset.Subset.antisymm
      (fun k hk => by
        by_contra hk'
        exact hn ⟨k, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk, hk'⟩)⟩)
      (fun k hk => by
        by_contra hk'
        exact hn ⟨k, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hk'⟩)⟩))
  let k := D.min' hD
  have hk := D.min'_mem hD
  have hsmall (a : ℤ) (ha : a < k) : a ∈ A ↔ a ∈ B := by
    constructor
    · intro hAa
      by_contra hBa
      have hm : a ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hAa, hBa⟩)
      exact ha.not_ge (D.min'_le a hm)
    · intro hBa
      by_contra hAa
      have hm : a ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hBa, hAa⟩)
      exact ha.not_ge (D.min'_le a hm)
  rcases Finset.mem_union.mp hk with hk | hk
  · obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hk
    exact cover_minimum_difference_impossible ha hb (fun a ha => (hsmall a ha).mpr)
      hAdisj hA hB
  · obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hk
    exact cover_minimum_difference_impossible ha hb (fun a ha => (hsmall a ha).mp)
      hBdisj hB hA

/-- Both actual weak flag sets in the original absolute coordinate frame. -/
def completeMiddleFlags {r : ℕ} (B : WeakCap r) : Finset ℤ × Finset ℤ :=
  (Finset.univ.image B.X, Finset.univ.image B.Y)

private theorem completion_flag_membership {r p w : ℕ} {B : WeakCap r}
    (h : BoardOnMiddle B p w) {k : ℤ} (hk : k ∈ Finset.Ioo (w : ℤ) p) :
    (k ∈ (completeMiddleFlags B).1 ↔ k ∈ betaX (middleCompletion h).cells) ∧
      (k ∈ (completeMiddleFlags B).2 ↔ k ∈ betaY (middleCompletion h).cells) := by
  let P := middleCompletion h
  obtain ⟨hx, hy⟩ := middle_completion_lists h
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hk
  constructor
  · change k ∈ Finset.univ.image B.X ↔ k ∈ betaX P.cells
    rw [SkewRibbonPeriod.betaX_cells P, hx]
    constructor
    · intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr
        ⟨i.succ, Finset.mem_univ _, by simpa only [Fin.cases_succ] using hi⟩
    · intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      induction i using Fin.cases with
      | zero =>
        rw [Fin.cases_zero] at hi
        omega
      | succ i =>
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simpa only [Fin.cases_succ] using hi⟩
  · change k ∈ Finset.univ.image B.Y ↔ k ∈ betaY P.cells
    rw [SkewRibbonPeriod.betaY_cells P, hy]
    constructor
    · intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr
        ⟨i.castSucc, Finset.mem_univ _, by simpa only [Fin.lastCases_castSucc] using hi⟩
    · intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last] at hi
        omega
      | cast i =>
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, by simpa only [Fin.lastCases_castSucc] using hi⟩

private theorem complete_flags_subset {r p w : ℕ} {B : WeakCap r} (h : BoardOnMiddle B p w) :
    (completeMiddleFlags B).1 ⊆ Finset.Ioo (w : ℤ) p ∧
      (completeMiddleFlags B).2 ⊆ Finset.Ioo (w : ℤ) p := by
  constructor
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ioo.mpr ⟨(h.col_gt i).trans_le (B.Y_le i), h.row_lt i⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ioo.mpr ⟨h.col_gt i, (B.Y_le i).trans_lt (h.row_lt i)⟩

private theorem same_tile_atlas_flags {U V T : Diagram} (hT : IsConnectedSkew T)
    (hU : ∃ u, U = translate u T) (hV : ∃ v, V = translate v T) :
    betaX U = betaX V ∧ betaY U = betaY V := by
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  have hprofile : cellProfile (translate u T) = cellProfile (translate v T) :=
    (cellProfile_translate hT u).trans (cellProfile_translate hT v).symm
  exact ⟨congrArg (fun P : AnyProfile => Finset.univ.image P.2.xi) hprofile,
    congrArg (fun P : AnyProfile => Finset.univ.image P.2.zeta) hprofile⟩

private theorem saturated_tiles_return {r s p w : ℕ} {Y : WeakCap r} {E : WeakCap s}
    (hY : BoardOnMiddle Y p w) (hE : BoardOnMiddle E p w) (hdet : Y.detA = E.detA)
    {T : Diagram} (hT : IsConnectedSkew T) (hself : ∃ v, rotate T = translate v T)
    (tiles : ∀ D ∈ middlePositiveComponents hE, ∃ v, D = translate v T)
    (cover : (middlePositiveComponents hE).biUnion closedComponentSeats = Finset.Ioo (w : ℤ) p) :
    completeMiddleFlags Y = completeMiddleFlags E ∧
      (middlePositiveComponents hY).card = (middlePositiveComponents hE).card := by
  classical
  let A := middlePositiveComponents hY
  let B := middlePositiveComponents hE
  let m := span T
  have hbag : A.val.map cellSchur = B.val.map cellSchur := middle_connected_wholes_of_det hY hE hdet
  have hc : A.card = B.card := by
    have e := congrArg Multiset.card hbag
    simpa only [Finset.card, Multiset.card_map] using e
  have hYtiles (D : Diagram) (hd : D ∈ A) : ∃ v, D = translate v T := by
    have hm : cellSchur D ∈ A.val.map cellSchur :=
      Multiset.mem_map.mpr ⟨D, hd, rfl⟩
    rw [hbag] at hm
    obtain ⟨D', hd', hDD'⟩ := Multiset.mem_map.mp hm
    obtain ⟨v, hv⟩ := tiles D' hd'
    have hs : cellSchur T = cellSchur D := by rwa [hv, cellSchur_translate] at hDD'
    exact self_rotation_singleton hT (middle_component_connected (h := hY) hd) hself hs
  have hAs (D : Diagram) (hd : D ∈ A) : span D = m := by
    obtain ⟨v, rfl⟩ := hYtiles D hd
    exact span_translate v
  have hBs (D : Diagram) (hd : D ∈ B) : span D = m := by
    obtain ⟨v, rfl⟩ := tiles D hd
    exact span_translate v
  have hAcover : A.biUnion closedComponentSeats = Finset.Ioo (w : ℤ) p := by
    apply Finset.eq_of_subset_of_card_le (middle_cover_subset hY)
    rw [middle_cover_card hY m hAs, ← cover, middle_cover_card hE m hBs]
    exact (congrArg (fun n => n * (m + 1)) hc).ge
  have hAcover' : (coverStarts A).biUnion (fun x => Finset.Icc x (x + (m : ℤ))) =
      Finset.Ioo (w : ℤ) p := (starts_cover_iff hAs).trans hAcover
  have hBcover' : (coverStarts B).biUnion (fun x => Finset.Icc x (x + (m : ℤ))) =
      Finset.Ioo (w : ℤ) p := (starts_cover_iff hBs).trans cover
  have hstart : coverStarts A = coverStarts B :=
    exact_cover_start_eq
      (fun _ ha _ hb he => start_intervals_disjoint hY hAs ha hb he)
      (fun _ ha _ hb he => start_intervals_disjoint hE hBs ha hb he) hAcover' hBcover'
  have local_flags (k : ℤ) (hk : k ∈ Finset.Ioo (w : ℤ) p) :
      (k ∈ (completeMiddleFlags Y).1 ↔ k ∈ (completeMiddleFlags E).1) ∧
        (k ∈ (completeMiddleFlags Y).2 ↔ k ∈ (completeMiddleFlags E).2) := by
    have hkA : k ∈ A.biUnion closedComponentSeats := hAcover.symm ▸ hk
    obtain ⟨U, hU, hUk⟩ := Finset.mem_biUnion.mp hkA
    have ht : minContent U ∈ coverStarts B :=
      hstart ▸ Finset.mem_image_of_mem minContent hU
    obtain ⟨V, hV, hVU⟩ := Finset.mem_image.mp ht
    have hUV : closedComponentSeats U = closedComponentSeats V := by
      unfold closedComponentSeats
      rw [hVU, hAs U hU, hBs V hV]
    have hVk : k ∈ closedComponentSeats V := hUV ▸ hUk
    obtain ⟨hVX, hVY⟩ := (component_seats_and_flags hE hV).2 k hVk
    obtain ⟨hUX, hUY⟩ := (component_seats_and_flags hY hU).2 k hUk
    obtain ⟨heX, heY⟩ := same_tile_atlas_flags hT (hYtiles U hU) (tiles V hV)
    rw [hVU, ← heX] at hVX
    rw [hVU, ← heY] at hVY
    obtain ⟨hxY, hyY⟩ := completion_flag_membership hY hk
    obtain ⟨hxE, hyE⟩ := completion_flag_membership hE hk
    exact ⟨hxY.trans (hUX.trans (hVX.symm.trans hxE.symm)),
      hyY.trans (hUY.trans (hVY.symm.trans hyE.symm))⟩
  refine ⟨Prod.ext ?_ ?_, hc⟩
  · ext k
    by_cases hk : k ∈ Finset.Ioo (w : ℤ) p
    · exact (local_flags k hk).1
    · exact iff_of_false (fun hh => hk ((complete_flags_subset hY).1 hh))
        (fun hh => hk ((complete_flags_subset hE).1 hh))
  · ext k
    by_cases hk : k ∈ Finset.Ioo (w : ℤ) p
    · exact (local_flags k hk).2
    · exact iff_of_false (fun hh => hk ((complete_flags_subset hY).2 hh))
        (fun hh => hk ((complete_flags_subset hE).2 hh))

/-- One actual native self-turning component whose closed interval fills the
middle fixes both complete actual flag lists and the single occurrence. -/
theorem middle_return_of_one_filled_component {r s p w : ℕ} {Y : WeakCap r} {E : WeakCap s}
    (hY : BoardOnMiddle Y p w) (hE : BoardOnMiddle E p w) (hdet : Y.detA = E.detA)
    {T : Diagram} (hT : T ∈ middlePositiveComponents hE) (hself : ∃ v, rotate T = translate v T)
    (hfill : closedComponentSeats T = Finset.Ioo (w : ℤ) p) :
    completeMiddleFlags Y = completeMiddleFlags E ∧ (middlePositiveComponents hY).card = 1 := by
  have hSingle : middlePositiveComponents hE = {T} := by
    classical
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hT, fun D hD => ?_⟩
    by_contra hne
    have hz : minContent D ∈ closedComponentSeats D :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hzT := (component_seats_and_flags hE hD).1 hz
    rw [← hfill] at hzT
    exact Finset.disjoint_left.mp (middle_seats_disjoint hE hD hT hne) hz hzT
  have tiles (D : Diagram) (hD : D ∈ middlePositiveComponents hE) : ∃ v, D = translate v T := by
    rw [hSingle, Finset.mem_singleton] at hD
    subst D
    exact ⟨0, SkewGluing.translate_zero.symm⟩
  have cover : (middlePositiveComponents hE).biUnion closedComponentSeats =
      Finset.Ioo (w : ℤ) p := by
    classical
    rw [hSingle, Finset.singleton_biUnion, hfill]
  obtain ⟨hflags, hcard⟩ :=
    saturated_tiles_return hY hE hdet (middle_component_connected hT) hself tiles cover
  rw [hSingle, Finset.card_singleton] at hcard
  exact ⟨hflags, hcard⟩

/-- A complete native tiling by one self-turning shape returns every literal
flag. The unit-count receipt excludes a transferred strict scalar even though
the determinant itself does not see scalar units. -/
theorem middle_return_of_selfturn_tiling {r s p w : ℕ} {Y : WeakCap r} {E : WeakCap s}
    (hY : BoardOnMiddle Y p w) (hE : BoardOnMiddle E p w) (hdet : Y.detA = E.detA) (hr : r = s)
    {T : Diagram} (hT : IsConnectedSkew T) (hself : ∃ v, rotate T = translate v T)
    (tiles : ∀ D ∈ middlePositiveComponents hE, ∃ v, D = translate v T)
    (cover : (middlePositiveComponents hE).biUnion closedComponentSeats = Finset.Ioo (w : ℤ) p)
    (hunit : (strictUnitSlots E).card = 0) :
    completeMiddleFlags Y = completeMiddleFlags E ∧ (strictUnitSlots Y).card = 0 := by
  exact ⟨(saturated_tiles_return hY hE hdet hT hself tiles cover).1,
    (strict_unit_count_of_determinant_rank Y E hdet hr).trans hunit⟩

/-- The selected middle of a complete original proper board is confined to `J`
in both lists. The column bound uses the actual square cut after `w`. -/
theorem middle_board_on_open_band {r p w : ℕ} (B : WeakCap r) (hp : 0 < p)
    (hW : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i) :
    BoardOnMiddle (middleWeakCap B p w) p w := by
  let M := middleSlots B p w
  have hm (i : Fin M.card) : M.orderEmbOfFin rfl i ∈ M :=
    Finset.orderEmbOfFin_mem _ _ _
  refine ⟨hp, ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (hm i)).2
  · intro i
    exact (hW _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hm i)).1).2

private theorem complete_middle_flags_restrict {r : ℕ} (B : WeakCap r) (p w : ℕ) :
    completeMiddleFlags (middleWeakCap B p w) = middleFlags B p w := by
  let M := middleSlots B p w
  have eq (f : Fin r → ℤ) :
      Finset.univ.image (f ∘ M.orderEmbOfFin rfl) = M.image f := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image.mpr ⟨M.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem _ _ _, hi⟩
    · intro hk
      obtain ⟨i, hmem, hi⟩ := Finset.mem_image.mp hk
      have h : i ∈ Set.range (M.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      obtain ⟨j, hj⟩ := h
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_univ _, by simpa only [Function.comp_apply, hj] using hi⟩
  exact Prod.ext (eq B.X) (eq B.Y)

/-- Apply the literal one-component gate to the actual middle restrictions of the
two original proper boards, using the individual determinant, not an aggregate. -/
theorem actual_middle_return_of_one_filled_component {r s p w : ℕ}
    {Y : WeakCap r} {E : WeakCap s} (hp : 0 < p)
    (hYw : ∀ i, (w : ℤ) < Y.X i ↔ (w : ℤ) < Y.Y i)
    (hEw : ∀ i, (w : ℤ) < E.X i ↔ (w : ℤ) < E.Y i)
    (hdet : (middleWeakCap Y p w).detA = (middleWeakCap E p w).detA)
    {T : Diagram} (hT : T ∈ middlePositiveComponents (middle_board_on_open_band E hp hEw))
    (hself : ∃ v, rotate T = translate v T)
    (hfill : closedComponentSeats T = Finset.Ioo (w : ℤ) p) :
    middleFlags Y p w = middleFlags E p w ∧
      (middlePositiveComponents (middle_board_on_open_band Y hp hYw)).card = 1 := by
  have h := middle_return_of_one_filled_component (middle_board_on_open_band Y hp hYw)
    (middle_board_on_open_band E hp hEw) hdet hT hself hfill
  simpa only [complete_middle_flags_restrict] using h

/-- Apply the literal repeated-tile gate to the actual middle restrictions of
the original proper boards. The individual retained rank returns the unit count. -/
theorem actual_middle_return_of_selfturn_tiling {r s p w : ℕ}
    {Y : WeakCap r} {E : WeakCap s} (hp : 0 < p)
    (hYw : ∀ i, (w : ℤ) < Y.X i ↔ (w : ℤ) < Y.Y i)
    (hEw : ∀ i, (w : ℤ) < E.X i ↔ (w : ℤ) < E.Y i)
    (hdet : (middleWeakCap Y p w).detA = (middleWeakCap E p w).detA)
    (hr : (middleSlots Y p w).card = (middleSlots E p w).card)
    {T : Diagram} (hT : IsConnectedSkew T) (hself : ∃ v, rotate T = translate v T)
    (tiles : ∀ D ∈ middlePositiveComponents (middle_board_on_open_band E hp hEw),
      ∃ v, D = translate v T)
    (cover : (middlePositiveComponents (middle_board_on_open_band E hp hEw)).biUnion
      closedComponentSeats = Finset.Ioo (w : ℤ) p)
    (hunit : (strictUnitSlots (middleWeakCap E p w)).card = 0) :
    middleFlags Y p w = middleFlags E p w ∧ (strictUnitSlots (middleWeakCap Y p w)).card = 0 := by
  have h := middle_return_of_selfturn_tiling (middle_board_on_open_band Y hp hYw)
    (middle_board_on_open_band E hp hEw) hdet hr hT hself tiles cover hunit
  simpa only [complete_middle_flags_restrict] using h

/-- Equal complete flag sets give equal decreasing lists in the original frame.
This statement preserves the full board, including both flags of every scalar unit. -/
theorem ordered_middle_lists_of_flag_eq {r s : ℕ} (A : WeakCap r) (B : WeakCap s)
    (h : completeMiddleFlags A = completeMiddleFlags B) :
    ∃ e : r = s, (∀ i, A.X i = B.X (Fin.cast e i)) ∧ (∀ i, A.Y i = B.Y (Fin.cast e i)) := by
  classical
  have counts {n : ℕ} (f : Fin n → ℤ) (hf : Function.Injective f) :
      (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hx : Finset.univ.image A.X = Finset.univ.image B.X := congrArg Prod.fst h
  have hy : Finset.univ.image A.Y = Finset.univ.image B.Y := congrArg Prod.snd h
  have e : r = s :=
    (counts A.X A.X_anti.injective).symm.trans
      ((congrArg Finset.card hx).trans (counts B.X B.X_anti.injective))
  subst s
  have sorted {f g : Fin r → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
      (hs : Finset.univ.image f = Finset.univ.image g) : f = g := by
    let S := Finset.univ.image f
    have hr : S.card = r := counts f hf.injective
    exact (SkewRibbonPeriod.Contacts.desc_unique hr hf
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans
      (SkewRibbonPeriod.Contacts.desc_unique hr hg
        (fun i => by
          change g i ∈ Finset.univ.image f
          rw [hs]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
  exact ⟨rfl, congrFun (sorted A.X_anti B.X_anti hx), congrFun (sorted A.Y_anti B.Y_anti hy)⟩

/-- The actual native middle in the marked inner, in the original physical
coordinate frame. The confinement is a true child-cut receipt. -/
theorem legal_native_middle_on_band {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) :
    BoardOnMiddle (middleWeakCap (profileProperCap (cellProfile η.E).2)
      η.period.toNat η.width) η.period.toNat η.width := by
  obtain ⟨_, _, hw, _, _⟩ := individual_middle_from_legal_cell hη hq hη.1.1 rfl
  exact middle_board_on_open_band _ (by have := hη.period_pos; omega) hw

/-- The complete unordered connected whole inventory of the actual coequal
child's middle, together with its independent count of strict units. -/
theorem original_cell_middle_inventory {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Y : Diagram} (hY : IsConnectedSkew Y) (hs : cellSchur Y = cellSchur η.E) :
    let p := η.period.toNat
    let A := middleWeakCap (profileProperCap (cellProfile Y).2) p η.width
    let B := middleWeakCap (profileProperCap (cellProfile η.E).2) p η.width
    ∃ hA : BoardOnMiddle A p η.width,
      (middlePositiveComponents hA).val.map cellSchur =
        (middlePositiveComponents (legal_native_middle_on_band hη hq)).val.map cellSchur ∧
      (strictUnitSlots A).card = (strictUnitSlots B).card := by
  dsimp only
  obtain ⟨_, _, hw, _, hd, _, hu⟩ := individual_middle_from_legal_cell hη hq hY hs
  have hp : 0 < η.period.toNat := by omega
  refine ⟨middle_board_on_open_band _ hp hw, ?_, hu⟩
  exact middle_connected_wholes_of_det _ _ hd

/-- The empty or full-unit original native middle returns literally as soon
as the actual connected child is coequal. -/
theorem original_cell_middle_return_of_extreme_rank {η : MarkedInner}
    (hη : η.IsLegal) (hq : 2 ≤ η.period) {Y : Diagram}
    (hY : IsConnectedSkew Y) (hs : cellSchur Y = cellSchur η.E)
    (he : let p := η.period.toNat
      let B := profileProperCap (cellProfile η.E).2
      (middleSlots B p η.width).card = 0 ∨
        (middleSlots B p η.width).card = (Finset.Ioo (η.width : ℤ) p).card) :
    middleFlags (profileProperCap (cellProfile Y).2) η.period.toNat η.width =
      middleFlags (profileProperCap (cellProfile η.E).2) η.period.toNat η.width := by
  obtain ⟨hyp, hep, hyw, hew, _, hr, _⟩ := individual_middle_from_legal_cell hη hq hY hs
  exact middle_flags_equal_of_extreme_rank _ _ hyw hew hyp hep hr he

/-- The one-component literal gate applies to the actual original coequal
marked child, with no supplied cut or cap-product hypothesis. -/
theorem original_cell_middle_return_of_filled_component {η : MarkedInner}
    (hη : η.IsLegal) (hq : 2 ≤ η.period) {Y T : Diagram}
    (hY : IsConnectedSkew Y) (hs : cellSchur Y = cellSchur η.E)
    (ht : T ∈ middlePositiveComponents (legal_native_middle_on_band hη hq))
    (hself : ∃ v, rotate T = translate v T)
    (hfill : closedComponentSeats T = Finset.Ioo (η.width : ℤ) η.period.toNat) :
    middleFlags (profileProperCap (cellProfile Y).2) η.period.toNat η.width =
      middleFlags (profileProperCap (cellProfile η.E).2) η.period.toNat η.width := by
  obtain ⟨_, _, hw, hew, hd, _, _⟩ := individual_middle_from_legal_cell hη hq hY hs
  exact (actual_middle_return_of_one_filled_component (by omega) hw hew hd ht hself hfill).1

/-- The original repeated-tile literal gate and its strict-unit conclusion,
read directly from the actual original coequal child and legal native mark. -/
theorem original_cell_middle_return_of_tiling {η : MarkedInner}
    (hη : η.IsLegal) (hq : 2 ≤ η.period) {Y T : Diagram}
    (hY : IsConnectedSkew Y) (hs : cellSchur Y = cellSchur η.E)
    (ht : IsConnectedSkew T) (hself : ∃ v, rotate T = translate v T)
    (tiles : ∀ D ∈ middlePositiveComponents (legal_native_middle_on_band hη hq),
      ∃ v, D = translate v T)
    (hfill : (middlePositiveComponents (legal_native_middle_on_band hη hq)).biUnion
      closedComponentSeats = Finset.Ioo (η.width : ℤ) η.period.toNat)
    (hunit : (strictUnitSlots (middleWeakCap (profileProperCap (cellProfile η.E).2)
      η.period.toNat η.width)).card = 0) :
    middleFlags (profileProperCap (cellProfile Y).2) η.period.toNat η.width =
      middleFlags (profileProperCap (cellProfile η.E).2) η.period.toNat η.width ∧
    (strictUnitSlots (middleWeakCap (profileProperCap (cellProfile Y).2)
      η.period.toNat η.width)).card = 0 := by
  obtain ⟨_, _, hw, hew, hd, hr, _⟩ := individual_middle_from_legal_cell hη hq hY hs
  exact actual_middle_return_of_selfturn_tiling (by omega) hw hew hd hr ht hself tiles hfill hunit

end SkewRestorationBash
