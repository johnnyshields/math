import SkewAreaInduction.PureAdmission
import SkewAreaInduction.LeastSiteGeometry
import SkewJacobiNegative.RestorationComponents
import SkewClassInflation.CellProfiles
import SkewClassInflation.Lowering

/-!
# Unit-free mixed run inventory

The least ordinary degree measures all physical units, including those inside a run.
The top ordinary layer removes units but does not remove any positive occurrence of the
least generator. Thus uncontracted run products are a separate observation from the top
coefficient in the least physical generator.
-/

namespace SkewAreaInduction

open SkewGluing MvPolynomial
open scoped BigOperators

/-- The common native flags of a profile are exactly its physical unit positions. -/
def profileUnitPositions {n : ℕ} (P : Profile n) : Finset ℤ :=
  (Finset.univ.image P.xi) ∩ (Finset.univ.image P.zeta)

/-- Counts every unit in the actual complete board, not just units at adjacent seams. -/
noncomputable def physicalUnitCount (F : Diagram) : ℕ :=
  (profileUnitPositions (cellProfile F).2).card

/-- The least occupied ordinary degree is the order left by complete common-flag cancellation. -/
theorem profile_least_ordinary_degree {n : ℕ} (P : Profile n) :
    IsLeast {j : ℕ | homogeneousComponent j P.schur ≠ 0}
      (n + 1 - (profileUnitPositions P).card) := by
  classical
  let D := (SkewClassInflation.ofGluingProfile P).toBetaDiagram
  have hD : D.Connected := SkewJacobiNegative.Gluing.Profile.toBetaDiagram_connected _
  obtain ⟨k, C, hC, hZero, Z, hZ, hord, hrest⟩ := D.exists_restoration hD
  let R := C.restore hC hZero Z hZ
  have hschur : R.schur = P.schur := by
    calc
      R.schur = (R.castOrder hord).schur := (R.castOrder_schur hord).symm
      _ = D.schur := congrArg (fun T => T.schur) hrest
      _ = P.schur := (SkewClassInflation.gluingProfile_schur
        (SkewClassInflation.ofGluingProfile P)).symm
  have hZeq : D.commonPositions = Z := by
    rw [← hrest, SkewJacobiNegative.BetaDiagram.commonPositions,
      SkewJacobiNegative.BetaDiagram.castOrder_rowSet,
      SkewJacobiNegative.BetaDiagram.castOrder_colSet]
    exact C.restore_commonPositions hC hZero Z hZ
  have hflags : profileUnitPositions P = D.commonPositions := rfl
  have hord' : n + 1 - (profileUnitPositions P).card = k + 1 := by
    rw [hflags, hZeq]
    omega
  rw [hord', ← hschur]
  have hr := C.available_disjoint_rows Z hZ
  have hc := C.available_disjoint_cols Z hZ
  have hRr := C.restore_rowSet hC hZero Z hZ
  have hRc := C.restore_colSet hC hZero Z hZ
  constructor
  · change homogeneousComponent (k + 1) R.schur ≠ 0
    rw [← SkewJacobiNegative.ordinaryComponent_eq_homogeneousComponent]
    exact C.restoration_lowest_nonzero hZero Z hr hc R hRr hRc
  · intro j hj
    change homogeneousComponent j R.schur ≠ 0 at hj
    rw [← SkewJacobiNegative.ordinaryComponent_eq_homogeneousComponent] at hj
    by_contra! hlt
    exact hj (C.restoration_coeff_below hZero Z hr hc R hRr hRc j hlt)

/-- Equality of complete connected Schur functions preserves the full native unit count. -/
theorem physical_unit_count_eq_of_full_eq {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) :
    physicalUnitCount F = physicalUnitCount H := by
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  have he : P.schur = Q.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hr := (Profile.rows_eq_of_schur_eq he).1
  have hp := profile_least_ordinary_degree P
  have hq := profile_least_ordinary_degree Q
  rw [← he] at hq
  have hd := hp.unique hq
  have hbound {m : ℕ} (X : Profile m) : (profileUnitPositions X).card ≤ m + 1 := by
    unfold profileUnitPositions
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      ((Finset.card_image_le).trans_eq (by simp))
  have hf := hbound P
  have hh := hbound Q
  change (profileUnitPositions P).card = (profileUnitPositions Q).card
  omega

/-- The complete board with zero and negative raws set to zero. Positive raws stay tied,
including every occurrence of the least positive generator. -/
noncomputable def ordinaryTopBoard {n : ℕ} (P : Profile n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  fun i j => if 0 < rawIndex P i j then hh (rawIndex P i j) else 0

/-- The complete rank-degree component is the determinant of the positive-only board. -/
theorem profile_ordinary_top_eq_det {n : ℕ} (P : Profile n) :
    homogeneousComponent (n + 1) P.schur = (ordinaryTopBoard P).det := by
  classical
  rw [Profile.schur_eq_betaDet, betaDet_eq_sum, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, Units.smul_def]
  congr 1
  simpa only [ordinaryTopBoard, rawIndex, SkewClassInflation.gluing_hh_eq_complete,
    Finset.card_univ, Fintype.card_fin] using
    (SkewClassInflation.top_component_complete_prod Finset.univ (fun i => P.xi (σ i) - P.zeta i))

/-- Having no common flags means that no physical matrix site is a true unit. -/
theorem profile_unit_positions_eq_empty_iff {n : ℕ} (P : Profile n) :
    profileUnitPositions P = ∅ ↔ ∀ i j, rawIndex P i j ≠ 0 := by
  constructor
  · intro he i j hij
    have heq : P.xi i = P.zeta j := sub_eq_zero.mp hij
    have hx : P.xi i ∈ profileUnitPositions P := by
      apply Finset.mem_inter.mpr
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩⟩
    simp [he] at hx
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hr, hc⟩ := Finset.mem_inter.mp hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
    exact h i j (sub_eq_zero.mpr (hi.trans hj.symm))

/-- On a unit-free run the top board keeps the entire actual determinant. -/
theorem ordinaryTopBoard_eq_jtMatrix_of_unit_free {n : ℕ} (P : Profile n)
    (hfree : profileUnitPositions P = ∅) : ordinaryTopBoard P = jtMatrix P.xi P.zeta := by
  apply Matrix.ext
  intro i j
  have hne := (profile_unit_positions_eq_empty_iff P).mp hfree i j
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · change P.xi i - P.zeta j < 0 at hneg
    simp only [ordinaryTopBoard, jtMatrix, rawIndex, Matrix.of_apply, hh_of_neg hneg,
      ite_eq_right (not_lt_of_ge hneg.le)]
  · exact ite_eq_left hpos

/-- Unit-free actual whole functions are homogeneous in ordinary degree at their actual rank. -/
theorem profile_schur_homogeneous_of_unit_free {n : ℕ} (P : Profile n)
    (hfree : profileUnitPositions P = ∅) : P.schur.IsHomogeneous (n + 1) := by
  have he := profile_ordinary_top_eq_det P
  rw [ordinaryTopBoard_eq_jtMatrix_of_unit_free P hfree, ← schur_eq_det_jtMatrix] at he
  rw [← he]
  exact homogeneousComponent_isHomogeneous _ _

/-- Prime matching for physically realized connected wholes, with literal normalization of each
factor. This can be used separately for uncontracted runs and for actual deletion children. -/
theorem connected_schur_multisets_eq_of_associated_products {f g : Multiset Lambda}
    (hf : ∀ x ∈ f, ∃ X : Diagram, IsConnectedSkew X ∧ cellSchur X = x)
    (hg : ∀ y ∈ g, ∃ Y : Diagram, IsConnectedSkew Y ∧ cellSchur Y = y)
    (hprod : Associated f.prod g.prod) : f = g := by
  have hp {s : Multiset Lambda}
      (hs : ∀ x ∈ s, ∃ X : Diagram, IsConnectedSkew X ∧ cellSchur X = x) :
      ∀ x ∈ s, Prime x := by
    intro x hx
    obtain ⟨X, hX, rfl⟩ := hs x hx
    exact (SkewRibbonPeriod.irreducible_cellSchur_connected hX).prime
  have hr := prime_factors_unique (hp hf) (hp hg) hprod
  apply Multiset.rel_eq.mp
  refine hr.mono fun x hx y hy hass => ?_
  obtain ⟨X, hX, rfl⟩ := hf x hx
  obtain ⟨Y, hY, rfl⟩ := hg y hy
  rw [SkewRibbonPeriod.cellSchur_eq_corner hX, SkewRibbonPeriod.cellSchur_eq_corner hY] at hass ⊢
  exact CornerGluing.cellSchur_eq_of_associated hX.1 hY.1 hass

/-- The uncontracted run product is determined by the ordinary top layer once its actual
block identity is supplied on each side. No contracted whole occurs in this cancellation. -/
theorem thicker_run_wholes_eq_of_ordinary_top_products {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (d : ℕ+) (a : ℕ)
    (hTopF : homogeneousComponent ((cellProfile F).1 + 1) (cellSchur F) =
      X d ^ a * (thickerRunWholes F d).prod)
    (hTopH : homogeneousComponent ((cellProfile H).1 + 1) (cellSchur H) =
      X d ^ a * (thickerRunWholes H d).prod) :
    thickerRunWholes F d = thickerRunWholes H d := by
  have he := (cellSchur_of_isConnectedSkew hF).symm.trans
    (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hr := (Profile.rows_eq_of_schur_eq he).1
  have hprod : (thickerRunWholes F d).prod = (thickerRunWholes H d).prod := by
    apply mul_left_cancel₀ (pow_ne_zero a (MvPolynomial.X_ne_zero d))
    rw [← hTopF, ← hTopH, hs, hr]
  have hreal {D : Diagram} (hD : IsConnectedSkew D) :
      ∀ s ∈ thickerRunWholes D d, ∃ B : Diagram, IsConnectedSkew B ∧ cellSchur B = s := by
    intro s hs
    obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hs
    exact ⟨_, actualThickerRun_connected hD d l, rfl⟩
  exact connected_schur_multisets_eq_of_associated_products (hreal hF) (hreal hH)
    (hprod ▸ Associated.refl _)

private theorem retained_row_le_column {k : ℕ} {a b : Fin (k + 1)} (hba : b ≤ a)
    (i : Fin k) : a.succAbove i ≤ b.succAbove i := by
  by_cases h : i.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    by_cases hi : i.castSucc < b
    · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi)]
      exact (Fin.castSucc_lt_succ (i := i)).le
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
      Fin.succAbove_of_le_castSucc _ _ (hba.trans (le_of_not_gt h))]

private theorem least_columns_deleted_mem {n : ℕ} (P : Profile (n + 1)) (d : ℕ+)
    (a b : Fin (n + 2)) (hab : rawIndex P a b = (d : ℤ)) (j : Fin (n + 1)) :
    b.succAbove j ∈ leastColumns P.xi P.zeta d ↔
      j ∈ leastColumns (P.xi ∘ a.succAbove) (P.zeta ∘ b.succAbove) d := by
  simp only [leastColumns, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, hi⟩
    have hia : i ≠ a := by
      intro he
      rw [he] at hi
      apply Fin.succAbove_ne b j
      apply P.zeta_strictAnti.injective
      change P.xi a - P.zeta b = (d : ℤ) at hab
      omega
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hia
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨a.succAbove i, hi⟩

private theorem least_columns_card_delete {n : ℕ} (P : Profile (n + 1)) (d : ℕ+)
    (a b : Fin (n + 2)) (hab : rawIndex P a b = (d : ℤ)) :
    (leastColumns P.xi P.zeta d).card =
      (leastColumns (P.xi ∘ a.succAbove) (P.zeta ∘ b.succAbove) d).card + 1 := by
  let emb : Fin (n + 1) ↪ Fin (n + 2) :=
    ⟨b.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  have he : (leastColumns (P.xi ∘ a.succAbove) (P.zeta ∘ b.succAbove) d).map emb =
      (leastColumns P.xi P.zeta d).erase b := by
    ext j
    simp only [Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succAbove_ne b i, (least_columns_deleted_mem P d a b hab i).mpr hi⟩
    · rintro ⟨hjb, hj⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjb
      exact ⟨i, (least_columns_deleted_mem P d a b hab i).mp hj, rfl⟩
  have hb : b ∈ leastColumns P.xi P.zeta d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hab⟩
  have hcard := congrArg Finset.card he
  rw [Finset.card_map, Finset.card_erase_of_mem hb] at hcard
  have hpos := Finset.card_pos.mpr ⟨b, hb⟩
  omega

/-- Expanding at a selected column removes exactly its unique physical least site, with
the sign of the actual row and column. The remaining marked columns are unchanged. -/
theorem least_layer_det_delete_site {n : ℕ} (P : Profile (n + 1)) (d : ℕ+)
    (a b : Fin (n + 2)) (hab : rawIndex P a b = (d : ℤ)) :
    (leastLayerBoard P.xi P.zeta d).det =
      (-1 : Lambda) ^ (a.val + b.val) *
        (leastLayerBoard (P.xi ∘ a.succAbove) (P.zeta ∘ b.succAbove) d).det := by
  classical
  let A := leastLayerBoard P.xi P.zeta d
  change A.det = _
  have hb : b ∈ leastColumns P.xi P.zeta d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hab⟩
  have hminor : A.submatrix a.succAbove b.succAbove =
      leastLayerBoard (P.xi ∘ a.succAbove) (P.zeta ∘ b.succAbove) d := by
    apply Matrix.ext
    intro i j
    have hmem := least_columns_deleted_mem P d a b hab j
    change (if b.succAbove j ∈ leastColumns P.xi P.zeta d then
      (if P.xi (a.succAbove i) - P.zeta (b.succAbove j) = (d : ℤ) then 1 else 0)
      else hh (P.xi (a.succAbove i) - P.zeta (b.succAbove j))) = _
    unfold leastLayerBoard
    by_cases h : b.succAbove j ∈ leastColumns P.xi P.zeta d
    · simp only [h, hmem.mp h, ite_true, Function.comp_apply]
    · simp only [h, hmem.not.mp h, ite_false, Function.comp_apply]
  change P.xi a - P.zeta b = (d : ℤ) at hab
  rw [Matrix.det_succ_column A b, Finset.sum_eq_single a]
  · have ha : A a b = 1 := by simp [A, leastLayerBoard, hb, hab]
    rw [ha, mul_one, hminor]
  · intro i _ hne
    have hi : P.xi i - P.zeta b ≠ (d : ℤ) := by
      intro h
      apply hne
      apply P.xi_strictAnti.injective
      omega
    simp [A, leastLayerBoard, hb, hi]
  · simp

private theorem least_layer_det_of_empty {n : ℕ} (P : Profile n) (d : ℕ+)
    (he : leastColumns P.xi P.zeta d = ∅) :
    (leastLayerBoard P.xi P.zeta d).det = P.schur := by
  rw [schur_eq_det_jtMatrix]
  apply congrArg Matrix.det
  ext i j
  simp [leastLayerBoard, he, jtMatrix]

/-- In a thicker run each diagonal exceeds `d`. Iterated deletion of the actual physical
`d` sites preserves this strict inequality. The resulting child is an actual connected
profile of unchanged span, not an uncontracted run or an arbitrary subdeterminant. -/
theorem exists_realized_strict_run_least_layer {n : ℕ} (P : Profile n) (d : ℕ+)
    (hdiag : ∀ i, (d : ℤ) < rawIndex P i i)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j) :
    ∃ (k : ℕ) (G : Profile k) (e : ℕ),
      n = k + (leastColumns P.xi P.zeta d).card ∧ span G.cells = span P.cells ∧
      (P.cells.card : ℤ) =
        G.cells.card + ((leastColumns P.xi P.zeta d).card : ℤ) * (d : ℤ) ∧
      (leastLayerBoard P.xi P.zeta d).det = (-1 : Lambda) ^ e * G.schur := by
  have hstop {m : ℕ} (Q : Profile m) (he : leastColumns Q.xi Q.zeta d = ∅) :
      ∃ (k : ℕ) (G : Profile k) (e : ℕ),
        m = k + (leastColumns Q.xi Q.zeta d).card ∧ span G.cells = span Q.cells ∧
        (Q.cells.card : ℤ) =
          G.cells.card + ((leastColumns Q.xi Q.zeta d).card : ℤ) * (d : ℤ) ∧
        (leastLayerBoard Q.xi Q.zeta d).det = (-1 : Lambda) ^ e * G.schur := by
    refine ⟨m, Q, 0, ?_, rfl, ?_, ?_⟩
    · simp [he]
    · simp [he]
    · simpa using least_layer_det_of_empty Q d he
  induction n with
  | zero =>
    apply hstop P
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨i, hij⟩ := (Finset.mem_filter.mp hj).2
    have he : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    subst i
    exact (ne_of_gt (hdiag j)) hij
  | succ n ih =>
    by_cases h : (leastColumns P.xi P.zeta d).Nonempty
    · obtain ⟨b, hb⟩ := h
      obtain ⟨a, hab⟩ := (Finset.mem_filter.mp hb).2
      have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
      obtain ⟨hp, ⟨i, j, hij⟩, hleast⟩ := min_positive_raw_index_spec P
      obtain ⟨u, hu⟩ := (min_diagonal_index_spec P).1
      have hdmin : minPositiveRawIndex P = (d : ℤ) := by
        apply le_antisymm
        · rw [← hab]
          exact hleast a b (by change 0 < P.xi a - P.zeta b; rw [hab]; exact hdpos)
        · rw [← hij]
          exact hmin i j (by rw [hij]; exact hp)
      have hshort : minPositiveRawIndex P < minDiagonalIndex P := by
        rw [hdmin, ← hu]
        exact hdiag u
      have hsite : rawIndex P a b = minPositiveRawIndex P := hab.trans hdmin.symm
      have hba := (strict_least_site_geometry P a b hsite hshort).1
      obtain ⟨Q, hX, hY, _, _, hspan, harea, _⟩ :=
        strict_least_site_realization P a b hsite hshort
      have hQraw (i j : Fin (n + 1)) :
          rawIndex Q i j = rawIndex P (a.succAbove i) (b.succAbove j) := by
        simp only [rawIndex, hX, hY, Function.comp_apply]
      have hQdiag (i : Fin (n + 1)) : (d : ℤ) < rawIndex Q i i := by
        have hr := P.xi_strictAnti.antitone (retained_row_le_column hba.le i)
        have hdi := hdiag (b.succAbove i)
        rw [hQraw]
        simp only [rawIndex] at hdi ⊢
        omega
      have hQmin (i j : Fin (n + 1)) (hpos : 0 < rawIndex Q i j) :
          (d : ℤ) ≤ rawIndex Q i j := by
        rw [hQraw] at hpos ⊢
        exact hmin _ _ hpos
      obtain ⟨k, G, e, hsize, hspan', harea', hG⟩ := ih Q hQdiag hQmin
      have hcount : (leastColumns P.xi P.zeta d).card =
          (leastColumns Q.xi Q.zeta d).card + 1 := by
        rw [hX, hY]
        exact least_columns_card_delete P d a b hab
      refine ⟨k, G, a.val + b.val + e, ?_, hspan'.trans hspan, ?_, ?_⟩
      · omega
      · rw [hcount, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        rw [hdmin] at harea
        linarith
      · rw [least_layer_det_delete_site P d a b hab, ← hX, ← hY, hG]
        simp only [pow_add, mul_assoc]
    · exact hstop P (Finset.not_nonempty_iff_eq_empty.mp h)

private theorem runLabel_partition {n : ℕ} (P : Profile n) (d : ℕ+) :
    (Finset.univ.image (runLabel P d) =
      (minimumRowSites P d).image (runLabel P d) ∪ thickerRunLabels P d) ∧
      Disjoint ((minimumRowSites P d).image (runLabel P d)) (thickerRunLabels P d) := by
  constructor
  · ext l
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      by_cases hi : i ∈ minimumRowSites P d
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · apply Finset.disjoint_left.mpr
    intro l hM hT
    obtain ⟨i, hi, hil⟩ := Finset.mem_image.mp hM
    obtain ⟨j, hj, hjl⟩ := Finset.mem_image.mp hT
    have he := runLabel_thin_inj hi (hil.trans hjl.symm)
    exact (Finset.mem_sdiff.mp hj).2 (he ▸ hi)

private theorem prod_run_blocks {n : ℕ} (P : Profile n) (d : ℕ+) (f : ℕ → Lambda) :
    (∏ l ∈ Finset.univ.image (runLabel P d), f l) =
      (∏ i ∈ minimumRowSites P d, f (runLabel P d i)) *
        ∏ l ∈ (thickerRunLabels P d).attach, f l.val := by
  obtain ⟨hparts, hd⟩ := runLabel_partition P d
  rw [hparts, Finset.prod_union hd,
    Finset.prod_image (fun i hi _ _ he => runLabel_thin_inj hi he),
    ← Finset.prod_attach (thickerRunLabels P d)]

private theorem raw_le_minimum_implies_column_le {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j)
    {i j : Fin (n + 1)} (h : rawIndex P i j ≤ (d : ℤ)) : j ≤ i := by
  by_contra! hij
  have hz := P.zeta_strictAnti hij
  have hd := hmin i i (raw_index_diagonal_pos P i)
  simp only [rawIndex] at h hd
  omega

private theorem least_site_same_block {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j)
    {i j : Fin (n + 1)} (h : rawIndex P i j = (d : ℤ)) :
    runLabel P d i = runLabel P d j := by
  have hji := raw_le_minimum_implies_column_le P d hmin h.le
  apply le_antisymm _ (runLabel_mono P d hji)
  by_contra! hlt
  have hz := (rawIndex_of_runLabel_lt P d hmin hlt).1
  have hd : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
  omega

private theorem cross_block_raw_neg_of_thick {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j)
    {i j : Fin (n + 1)} (h : runLabel P d j < runLabel P d i)
    (hi : i ∉ minimumRowSites P d) (hj : j ∉ minimumRowSites P d) :
    rawIndex P i j < 0 := by
  obtain ⟨hle, he⟩ := rawIndex_of_runLabel_lt P d hmin h
  by_contra! hn
  have hj' := he (le_antisymm hle hn)
  have hij : j ≤ i := Fin.le_def.mpr (by omega)
  apply (ne_of_lt h) ((runLabel_eq_iff_no_minimum_between hj hi hij).mpr ?_)
  rintro ⟨v, _, hjv, hvi⟩
  have hv₁ := Fin.lt_def.mp hjv
  have hv₂ := Fin.lt_def.mp hvi
  omega

private theorem min_column_selected {n : ℕ} {P : Profile n} {d : ℕ+} {j : Fin (n + 1)}
    (hj : j ∈ minimumRowSites P d) :
    j ∈ leastColumns P.xi P.zeta d :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, (Finset.mem_filter.mp hj).2⟩

private theorem min_column_unique {n : ℕ} {P : Profile n} {d : ℕ+}
    {i j : Fin (n + 1)} (hj : j ∈ minimumRowSites P d)
    (hij : P.xi i - P.zeta j = (d : ℤ)) : i = j := by
  have hdiag : P.xi j - P.zeta j = (d : ℤ) := (Finset.mem_filter.mp hj).2
  exact P.xi_strictAnti.injective (by omega)

private noncomputable def mixedLeastLayerBoard {n : ℕ} (P : Profile n) (d : ℕ+) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  fun i j => if i ∈ minimumRowSites P d then (if i = j then 1 else 0)
    else leastLayerBoard P.xi P.zeta d i j

private theorem mixed_least_layer_det {n : ℕ} (P : Profile n) (d : ℕ+) :
    (mixedLeastLayerBoard P d).det = (leastLayerBoard P.xi P.zeta d).det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  by_cases hf : ∀ i ∈ minimumRowSites P d, σ i = i
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ minimumRowSites P d
    · rw [hf j hj]
      have hraw : P.xi j - P.zeta j = (d : ℤ) := (Finset.mem_filter.mp hj).2
      simp [mixedLeastLayerBoard, leastLayerBoard, hj, min_column_selected hj, hraw]
    · have hs : σ j ∉ minimumRowSites P d := by
        intro hs
        have h := σ.injective (hf (σ j) hs)
        exact hj (h ▸ hs)
      simp [mixedLeastLayerBoard, hs]
  · push Not at hf
    obtain ⟨j, hj, hj'⟩ := hf
    have hraw : P.xi (σ j) - P.zeta j ≠ (d : ℤ) :=
      fun h => hj' (min_column_unique hj h)
    have hM : mixedLeastLayerBoard P d (σ j) j = 0 := by
      by_cases hi : σ j ∈ minimumRowSites P d
      · simp [mixedLeastLayerBoard, hi, hj']
      · simp [mixedLeastLayerBoard, hi, leastLayerBoard, min_column_selected hj, hraw]
    have hL : leastLayerBoard P.xi P.zeta d (σ j) j = 0 := by
      simp [leastLayerBoard, min_column_selected hj, hraw]
    rw [Finset.prod_eq_zero (f := fun i => mixedLeastLayerBoard P d (σ i) i)
        (Finset.mem_univ j) hM,
      Finset.prod_eq_zero (f := fun i => leastLayerBoard P.xi P.zeta d (σ i) i)
        (Finset.mem_univ j) hL]

private theorem mixed_least_layer_blockTriangular {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j) :
    (mixedLeastLayerBoard P d).BlockTriangular (runLabel P d) := by
  intro i j hij
  have hne : i ≠ j := fun he => (ne_of_lt hij) (he ▸ rfl)
  by_cases hi : i ∈ minimumRowSites P d
  · simp [mixedLeastLayerBoard, hi, hne]
  by_cases hj : j ∈ minimumRowSites P d
  · have hraw : P.xi i - P.zeta j ≠ (d : ℤ) := fun h => hne (min_column_unique hj h)
    simp [mixedLeastLayerBoard, hi, leastLayerBoard, min_column_selected hj, hraw]
  have hneg : P.xi i - P.zeta j < 0 := cross_block_raw_neg_of_thick P d hmin hij hi hj
  have hd : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
  have hraw : P.xi i - P.zeta j ≠ (d : ℤ) := by omega
  simp [mixedLeastLayerBoard, hi, leastLayerBoard, hraw, hh_of_neg hneg]

private theorem mixed_least_layer_thick_block {F : Diagram}
    (d : ℕ+) (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d})
    (hmin : ∀ i j, 0 < rawIndex (cellProfile F).2 i j →
      (d : ℤ) ≤ rawIndex (cellProfile F).2 i j)
    (Q : Profile (runRowsPred l.property))
    (hraw : ∀ i j, rawIndex Q i j = rawIndex (cellProfile F).2
      (runIndexEquiv l.property i).val (runIndexEquiv l.property j).val) :
    ((mixedLeastLayerBoard (cellProfile F).2 d).toSquareBlock
      (runLabel (cellProfile F).2 d) l.val).det =
        (leastLayerBoard Q.xi Q.zeta d).det := by
  let P := (cellProfile F).2
  let e := runIndexEquiv l.property
  rw [← Matrix.det_submatrix_equiv_self e]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  have hi : (e i).val ∉ minimumRowSites P d :=
    runFiber_thick l.property (mem_runFiber.mpr (e i).property)
  have hmem : (e j).val ∈ leastColumns P.xi P.zeta d ↔ j ∈ leastColumns Q.xi Q.zeta d := by
    simp only [leastColumns, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu⟩
      have hl := (least_site_same_block P d hmin hu).trans (e j).property
      let v : {i // runLabel P d i = l.val} := ⟨u, hl⟩
      obtain ⟨u', hv⟩ := e.surjective v
      have hval : (e u').val = u := congrArg Subtype.val hv
      exact ⟨u', by change rawIndex Q u' j = _; rw [hraw, hval]; exact hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨(e u).val, (hraw u j).symm.trans hu⟩
  change mixedLeastLayerBoard P d (e i).val (e j).val = _
  unfold mixedLeastLayerBoard leastLayerBoard
  have hij : P.xi (e i).val - P.zeta (e j).val = Q.xi i - Q.zeta j := (hraw i j).symm
  simp only [ite_eq_right hi, hij, hmem]

private theorem mixed_least_layer_thin_block {n : ℕ} (P : Profile n) (d : ℕ+)
    {i : Fin (n + 1)} (hi : i ∈ minimumRowSites P d) :
    ((mixedLeastLayerBoard P d).toSquareBlock (runLabel P d) (runLabel P d i)).det = 1 := by
  let _ : Unique {j : Fin (n + 1) // runLabel P d j = runLabel P d i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext (runLabel_thin_inj hi j.property.symm).symm⟩
  rw [Matrix.det_unique]
  change mixedLeastLayerBoard P d i i = 1
  simp [mixedLeastLayerBoard, hi]

private theorem associated_signed_product (e : ℕ) (p : Lambda) :
    Associated ((-1 : Lambda) ^ e * p) p := by
  apply (associated_isUnit_mul_left_iff ((isUnit_one.neg : IsUnit (-1 : Lambda)).pow e)).2
  exact Associated.refl _

private theorem connected_child_of_thick_block {F : Diagram} (hF : IsConnectedSkew F)
    (d : ℕ+) (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d})
    (hmin : ∀ i j, 0 < rawIndex (cellProfile F).2 i j →
      (d : ℤ) ≤ rawIndex (cellProfile F).2 i j) :
    let B := actualThickerRun F d l
    let P := (cellProfile F).2
    let R := (cellProfile B).2
    ∃ G : Diagram, IsConnectedSkew G ∧ span G = span B ∧
      (B.card : ℤ) = G.card + ((leastColumns R.xi R.zeta d).card : ℤ) * (d : ℤ) ∧
      Associated ((mixedLeastLayerBoard P d).toSquareBlock (runLabel P d) l.val).det
        (cellSchur G) := by
  dsimp only
  let P := (cellProfile F).2
  obtain ⟨Q, ⟨v, hB⟩, hraw⟩ := actualThickerRun_normalized hF d l
  have hQmin (i j) (h : 0 < rawIndex Q i j) : (d : ℤ) ≤ rawIndex Q i j := by
    rw [hraw] at h ⊢
    exact hmin _ _ h
  have hQdiag (i) : (d : ℤ) < rawIndex Q i i := by
    let a := (runIndexEquiv l.property i).val
    have ha := runFiber_thick l.property (mem_runFiber.mpr (runIndexEquiv l.property i).property)
    rw [hraw]
    change (d : ℤ) < rawIndex P a a
    have hd := hmin a a (raw_index_diagonal_pos P a)
    exact lt_of_le_of_ne hd (fun he => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩))
  obtain ⟨_, G, e, _, hspan, harea, hG⟩ := exists_realized_strict_run_least_layer Q d hQdiag hQmin
  have he : cellProfile (actualThickerRun F d l) = ⟨_, Q⟩ := cellProfile_of_eq_translate hB
  have hc := congrArg (fun S : AnyProfile => (leastColumns S.2.xi S.2.zeta d).card) he
  have hcard : (actualThickerRun F d l).card = Q.cells.card := by
    rw [hB]
    exact Finset.card_image_of_injective _ (add_left_injective _)
  refine ⟨G.cells, G.isConnectedSkew_cells, ?_, ?_, ?_⟩
  · rw [hB, span_translate, hspan]
  · rw [hcard, hc]
    exact harea
  · rw [mixed_least_layer_thick_block d l hmin Q hraw, hG]
    have hGS : cellSchur G.cells = G.schur := by
      rw [cellSchur_of_isConnectedSkew G.isConnectedSkew_cells, cellProfile_cells]
    rw [hGS]
    exact associated_signed_product e _

private theorem associated_prod_finset {ι : Type*} (s : Finset ι) (f g : ι → Lambda)
    (h : ∀ i ∈ s, Associated (f i) (g i)) :
    Associated (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul_mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The highest complete coefficient in the least generator factors, up to its native sign,
into the wholes of actual contracted children, one for each positioned thicker run.
Every child's span and exact occupied-area loss are recorded before comparing products. -/
theorem exists_contracted_thicker_run_layer {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex (cellProfile F).2 i j →
      (d : ℤ) ≤ rawIndex (cellProfile F).2 i j) :
    let P := (cellProfile F).2
    let L := thickerRunLabels P d
    ∃ G : {l // l ∈ L} → Diagram,
      (∀ l, let B := actualThickerRun F d l
        let R := (cellProfile B).2
        IsConnectedSkew (G l) ∧ span (G l) = span B ∧
          (B.card : ℤ) = (G l).card + ((leastColumns R.xi R.zeta d).card : ℤ) * (d : ℤ)) ∧
      Associated (leastLayerBoard P.xi P.zeta d).det
        (L.attach.val.map (fun l => cellSchur (G l))).prod := by
  classical
  dsimp only
  let P := (cellProfile F).2
  let L := thickerRunLabels P d
  choose G hGc hGs hGa hGd using fun l : {l // l ∈ L} =>
    connected_child_of_thick_block hF d l hmin
  refine ⟨G, fun l => ⟨hGc l, hGs l, hGa l⟩, ?_⟩
  change Associated (leastLayerBoard P.xi P.zeta d).det (∏ l ∈ L.attach, cellSchur (G l))
  rw [← mixed_least_layer_det P d, (mixed_least_layer_blockTriangular P d hmin).det,
    prod_run_blocks]
  have hone : (∏ i ∈ minimumRowSites P d,
      ((mixedLeastLayerBoard P d).toSquareBlock (runLabel P d) (runLabel P d i)).det) = 1 := by
    apply Finset.prod_eq_one
    exact fun i hi => mixed_least_layer_thin_block P d hi
  rw [hone, one_mul]
  exact associated_prod_finset _ _ _ (fun l _ => hGd l)

private theorem ordinary_top_thin_block {n : ℕ} (P : Profile n) (d : ℕ+)
    {i : Fin (n + 1)} (hi : i ∈ minimumRowSites P d) :
    ((ordinaryTopBoard P).toSquareBlock (runLabel P d) (runLabel P d i)).det = X d := by
  let _ : Unique {j : Fin (n + 1) // runLabel P d j = runLabel P d i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext (runLabel_thin_inj hi j.property.symm).symm⟩
  rw [Matrix.det_unique]
  change ordinaryTopBoard P i i = X d
  have hraw : rawIndex P i i = (d : ℤ) := (Finset.mem_filter.mp hi).2
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
  simp only [ordinaryTopBoard, hraw, ite_eq_left hdpos, hh_pnat]

private theorem ordinary_top_thick_block {F : Diagram} (hF : IsConnectedSkew F)
    (d : ℕ+) (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d})
    (hfree : physicalUnitCount (actualThickerRun F d l) = 0) :
    ((ordinaryTopBoard (cellProfile F).2).toSquareBlock
      (runLabel (cellProfile F).2 d) l.val).det = cellSchur (actualThickerRun F d l) := by
  let B := actualThickerRun F d l
  let e := runIndexEquiv l.property
  obtain ⟨Q, ⟨v, hB⟩, hraw⟩ := actualThickerRun_normalized hF d l
  have he : cellProfile B = ⟨_, Q⟩ := cellProfile_of_eq_translate hB
  have hQfree : profileUnitPositions Q = ∅ := by
    apply Finset.card_eq_zero.mp
    exact (congrArg (fun R : AnyProfile => (profileUnitPositions R.2).card) he).symm.trans hfree
  have hBS : cellSchur B = Q.schur := by
    rw [cellSchur_of_isConnectedSkew (actualThickerRun_connected hF d l), he]
  rw [← Matrix.det_submatrix_equiv_self e, hBS, schur_eq_det_jtMatrix,
    ← ordinaryTopBoard_eq_jtMatrix_of_unit_free Q hQfree]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change ordinaryTopBoard (cellProfile F).2 (e i).val (e j).val = ordinaryTopBoard Q i j
  simp only [ordinaryTopBoard, hraw i j, e]

/-- Independently of the contracted least layer, the top ordinary component is the product
of the actual uncontracted thicker run wholes and the ordinary minimum-row factor. -/
theorem ordinary_top_eq_uncontracted_runs {F : Diagram} (hF : IsConnectedSkew F)
    (d : ℕ+) (hmin : ∀ i j, 0 < rawIndex (cellProfile F).2 i j →
      (d : ℤ) ≤ rawIndex (cellProfile F).2 i j)
    (hfree : ∀ l, physicalUnitCount (actualThickerRun F d l) = 0) :
    homogeneousComponent ((cellProfile F).1 + 1) (cellSchur F) =
      X d ^ (minimumRowSites (cellProfile F).2 d).card * (thickerRunWholes F d).prod := by
  classical
  let P := (cellProfile F).2
  have htri : (ordinaryTopBoard P).BlockTriangular (runLabel P d) := by
    intro i j hij
    have hle := (rawIndex_of_runLabel_lt P d hmin hij).1
    exact ite_eq_right (not_lt_of_ge hle)
  rw [cellSchur_of_isConnectedSkew hF, profile_ordinary_top_eq_det P, htri.det, prod_run_blocks]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => ordinary_top_thin_block P d hi
  · change (∏ l ∈ (thickerRunLabels P d).attach,
      ((ordinaryTopBoard P).toSquareBlock (runLabel P d) l.val).det) =
      ∏ l ∈ (thickerRunLabels P d).attach, cellSchur (actualThickerRun F d l)
    exact Finset.prod_congr rfl fun l _ => ordinary_top_thick_block hF d l (hfree l)

private noncomputable def unitColumns {n : ℕ} (P : Profile n) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun j => ∃ i, rawIndex P i j = 0

private noncomputable def crossUnitColumns {n : ℕ} (P : Profile n) (d : ℕ+) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun j =>
    ∃ i, rawIndex P i j = 0 ∧ runLabel P d i ≠ runLabel P d j

private theorem cross_unit_columns_subset {n : ℕ} (P : Profile n) (d : ℕ+) :
    crossUnitColumns P d ⊆ unitColumns P := by
  intro j hj
  obtain ⟨i, hi, _⟩ := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi⟩

private theorem card_unitColumns {n : ℕ} (P : Profile n) :
    (unitColumns P).card = (profileUnitPositions P).card := by
  have he : (unitColumns P).image P.zeta = profileUnitPositions P := by
    ext z
    constructor
    · rintro hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, sub_eq_zero.mp hi⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    · rintro hz
      obtain ⟨hr, hc⟩ := Finset.mem_inter.mp hz
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, i, sub_eq_zero.mpr (hi.trans hj.symm)⟩, hj⟩
  rw [← he, Finset.card_image_of_injective _ P.zeta_strictAnti.injective]

private def blockSeams {n : ℕ} (f : Fin (n + 1) → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => f j.castSucc ≠ f j.succ

private theorem card_blockSeams_add_one {n : ℕ} (f : Fin (n + 1) → ℕ) (hf : Monotone f) :
    (blockSeams f).card + 1 = (Finset.univ.image f).card := by
  classical
  have hcut {i : Fin n} (hi : i ∈ blockSeams f) : f i.castSucc < f i.succ :=
    lt_of_le_of_ne (hf (Fin.castSucc_le_succ i)) (Finset.mem_filter.mp hi).2
  have hinj : Set.InjOn (fun i : Fin n => f i.succ) (blockSeams f) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hji
    · have h : i.succ ≤ j.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
      exact False.elim ((ne_of_lt ((hf h).trans_lt (hcut hj))) he)
    · exact hij
    · have h : j.succ ≤ i.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hji))
      exact False.elim ((ne_of_lt ((hf h).trans_lt (hcut hi))) he.symm)
  have hfirst : f 0 ∉ (blockSeams f).image (fun i => f i.succ) := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact (ne_of_gt ((hf (Fin.zero_le i.castSucc)).trans_lt (hcut hi))) he
  have he : Finset.univ.image f = insert (f 0) ((blockSeams f).image (fun i => f i.succ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      let S := (Finset.univ : Finset (Fin (n + 1))).filter fun j => f j = x
      have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let a := S.min' hS
      have ha : f a = x := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      by_cases ha0 : a = 0
      · exact Finset.mem_insert.mpr (Or.inl (by simpa only [ha0] using ha.symm))
      · have hpos : 0 < a.val := Fin.pos_iff_ne_zero.mpr ha0
        let j : Fin n := ⟨a.val - 1, by have := a.isLt; omega⟩
        have hj : j.succ = a := Fin.ext (by change a.val - 1 + 1 = a.val; omega)
        have hc : j ∈ blockSeams f := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          intro h
          rw [hj, ha] at h
          have hmem : j.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          have hle := Finset.min'_le S j.castSucc hmem
          exact (not_le_of_gt (Fin.castSucc_lt_succ (i := j))) (by simpa only [hj] using hle)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, hc, by rw [hj, ha]⟩))
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
  rw [he, Finset.card_insert_of_notMem hfirst, Finset.card_image_of_injOn hinj]

private theorem cross_unit_columns_eq_seams {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j) :
    crossUnitColumns P d =
      (blockSeams (runLabel P d)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨i, hraw, hne⟩ := (Finset.mem_filter.mp hj).2
    have hd : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
    have hjle := raw_le_minimum_implies_column_le P d hmin (hraw.le.trans hd.le)
    have hlt : runLabel P d j < runLabel P d i :=
      lt_of_le_of_ne (runLabel_mono P d hjle) hne.symm
    have hv := (rawIndex_of_runLabel_lt P d hmin hlt).2 hraw
    let k : Fin n := ⟨j.val, by have := i.isLt; omega⟩
    have hkj : k.castSucc = j := Fin.ext rfl
    have hki : k.succ = i := Fin.ext hv.symm
    apply Finset.mem_map.mpr
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hkj⟩
    rw [hkj, hki]
    exact hne.symm
  · intro hj
    obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp hj
    change k.castSucc = j at hkj
    subst j
    have hne : runLabel P d k.castSucc ≠ runLabel P d k.succ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.succ,
      rawIndex_adjacent_eq_zero_of_runLabel_ne P d hmin k hne, hne.symm⟩

private theorem card_cross_unit_columns_add_one {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j) :
    (crossUnitColumns P d).card + 1 =
      (minimumRowSites P d).card + (thickerRunLabels P d).card := by
  obtain ⟨he, hd⟩ := runLabel_partition P d
  rw [cross_unit_columns_eq_seams P d hmin, Finset.card_map,
    card_blockSeams_add_one (runLabel P d) (runLabel_mono P d), he, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injOn (fun _ hi _ _ hu => runLabel_thin_inj hi hu)]

private theorem thicker_runs_unit_free_iff_cross_units {F : Diagram} (hF : IsConnectedSkew F)
    (d : ℕ+) :
    (∀ l, physicalUnitCount (actualThickerRun F d l) = 0) ↔
      unitColumns (cellProfile F).2 = crossUnitColumns (cellProfile F).2 d := by
  classical
  let P := (cellProfile F).2
  constructor
  · intro hfree
    apply Finset.Subset.antisymm _ (cross_unit_columns_subset P d)
    intro j hj
    obtain ⟨i, hraw⟩ := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, i, hraw, ?_⟩
    intro hl
    have hi : i ∉ minimumRowSites P d := by
      intro hi
      have he := runLabel_thin_inj hi hl
      rw [← he] at hraw
      exact (ne_of_gt (raw_index_diagonal_pos P i)) hraw
    have hLi : runLabel P d i ∈ thickerRunLabels P d :=
      Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    let l : {l // l ∈ thickerRunLabels P d} := ⟨runLabel P d i, hLi⟩
    obtain ⟨Q, ⟨v, hQ⟩, hrawQ⟩ := actualThickerRun_normalized hF d l
    have he : cellProfile (actualThickerRun F d l) = ⟨_, Q⟩ := cellProfile_of_eq_translate hQ
    have he' := congrArg (fun S : AnyProfile => (profileUnitPositions S.2).card) he
    have hz : profileUnitPositions Q = ∅ :=
      Finset.card_eq_zero.mp (he'.symm.trans (hfree l))
    let e := runIndexEquiv l.property
    obtain ⟨i', hi'⟩ := e.surjective ⟨i, rfl⟩
    obtain ⟨j', hj'⟩ := e.surjective ⟨j, hl.symm⟩
    apply (profile_unit_positions_eq_empty_iff Q).mp hz i' j'
    rw [hrawQ, congrArg Subtype.val hi', congrArg Subtype.val hj']
    exact hraw
  · intro hall l
    obtain ⟨Q, ⟨v, hQ⟩, hrawQ⟩ := actualThickerRun_normalized hF d l
    have he : cellProfile (actualThickerRun F d l) = ⟨_, Q⟩ := cellProfile_of_eq_translate hQ
    have he' := congrArg (fun S : AnyProfile => (profileUnitPositions S.2).card) he
    refine he'.trans (Finset.card_eq_zero.mpr ((profile_unit_positions_eq_empty_iff Q).mpr ?_))
    intro i j hraw
    let e := runIndexEquiv l.property
    have hu : (e j).val ∈ unitColumns P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e i).val, (hrawQ i j).symm.trans hraw⟩
    rw [hall] at hu
    obtain ⟨a, ha, hne⟩ := (Finset.mem_filter.mp hu).2
    have hai : a = (e i).val := by
      apply P.xi_strictAnti.injective
      have hb : rawIndex P (e i).val (e j).val = 0 := (hrawQ i j).symm.trans hraw
      change P.xi a - P.zeta (e j).val = 0 at ha
      change P.xi (e i).val - P.zeta (e j).val = 0 at hb
      omega
    apply hne
    rw [hai, (e i).property, (e j).property]

private theorem minimum_row_sites_card_eq {m n : ℕ} {P : Profile m} {Q : Profile n}
    (hs : P.schur = Q.schur) (d : ℕ+) :
    (minimumRowSites P d).card = (minimumRowSites Q d).card := by
  have he {k : ℕ} (R : Profile k) :
      (minimumRowSites R d).card = R.rowMultiset.count (d : ℕ) := by
    rw [← Profile.betaMon_apply_rows, betaMon]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, hExp_apply, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp [minimumRowSites, rawIndex, R.xi_sub_zeta]
  rw [he, he, (Profile.rows_eq_of_schur_eq hs).2]

private theorem min_diagonal_eq_of_full_profile_eq {m n : ℕ} {P : Profile m} {Q : Profile n}
    (hs : P.schur = Q.schur) : minDiagonalIndex P = minDiagonalIndex Q := by
  have hle {a b : ℕ} {X : Profile a} {Y : Profile b} (hr : X.rowMultiset = Y.rowMultiset) :
      minDiagonalIndex Y ≤ minDiagonalIndex X := by
    obtain ⟨i, hi⟩ := (min_diagonal_index_spec X).1
    have hm : X.r i ∈ Y.rowMultiset := hr ▸ Profile.mem_rowMultiset.mpr ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := Profile.mem_rowMultiset.mp hm
    rw [← hi]
    calc
      minDiagonalIndex Y ≤ rawIndex Y j j := (min_diagonal_index_spec Y).2 j
      _ = rawIndex X i i := by rw [rawIndex, rawIndex, Y.xi_sub_zeta, X.xi_sub_zeta, hj]
  have hr := (Profile.rows_eq_of_schur_eq hs).2
  exact le_antisymm (hle hr.symm) (hle hr)

private theorem least_data_of_unit_free_entrance {m n : ℕ} {P : Profile m} {Q : Profile n}
    (hs : P.schur = Q.schur) (d : ℕ+)
    (hd : minPositiveRawIndex P = (d : ℤ)) (hdiag : minDiagonalIndex P = (d : ℤ)) :
    minPositiveRawIndex Q = (d : ℤ) ∧ minDiagonalIndex Q = (d : ℤ) ∧
      (leastColumns P.xi P.zeta d).card = (leastColumns Q.xi Q.zeta d).card ∧
      (minimumRowSites P d).card = (minimumRowSites Q d).card ∧
      (leastLayerBoard P.xi P.zeta d).det = (leastLayerBoard Q.xi Q.zeta d).det := by
  have hQdiag := (min_diagonal_eq_of_full_profile_eq hs).symm.trans hdiag
  have hdegree {k : ℕ} (R : Profile k) (e : ℕ+) (he : (e : ℤ) ≤ minDiagonalIndex R) :
      (markComplete e R.schur).natDegree = (leastColumns R.xi R.zeta e).card := by
    rw [Profile.schur_eq_betaDet]
    exact markComplete_betaDet_natDegree e R.xi_strictAnti R.zeta_strictAnti
      (fun i => he.trans ((min_diagonal_index_spec R).2 i))
  have hcount (e : ℕ+) (he : (e : ℤ) ≤ (d : ℤ)) :
      (leastColumns P.xi P.zeta e).card = (leastColumns Q.xi Q.zeta e).card := by
    rw [← hdegree P e (he.trans_eq hdiag.symm),
      ← hdegree Q e (he.trans_eq hQdiag.symm), hs]
  have hQmin : minPositiveRawIndex Q = (d : ℤ) := by
    have hle := min_positive_raw_index_le_min_diagonal_index Q
    rw [hQdiag] at hle
    apply le_antisymm hle
    by_contra! hlt
    obtain ⟨hpos, ⟨i, j, hij⟩, _⟩ := min_positive_raw_index_spec Q
    let e : ℕ+ := ⟨(minPositiveRawIndex Q).toNat, by omega⟩
    have he : (e : ℤ) = minPositiveRawIndex Q := Int.toNat_of_nonneg hpos.le
    have hEmpty : leastColumns P.xi P.zeta e = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨a, hab⟩ := (Finset.mem_filter.mp hb).2
      have ha : rawIndex P a b = (e : ℤ) := hab
      have hp := (min_positive_raw_index_spec P).2.2 a b (by rw [ha, he]; exact hpos)
      rw [ha, hd, he] at hp
      omega
    have hj : j ∈ leastColumns Q.xi Q.zeta e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij.trans he.symm⟩
    have hC := hcount e (he.trans_le hlt.le)
    rw [hEmpty, Finset.card_empty] at hC
    exact (ne_of_gt (Finset.card_pos.mpr ⟨j, hj⟩)) hC.symm
  have hCd := hcount d le_rfl
  refine ⟨hQmin, hQdiag, hCd, minimum_row_sites_card_eq hs d, ?_⟩
  rw [← markComplete_betaDet_top_coeff, ← markComplete_betaDet_top_coeff,
    ← Profile.schur_eq_betaDet, ← Profile.schur_eq_betaDet, hCd, hs]

/-- The unit-free mixed inventory. Equal complete least layers match the connected contracted
children and hence the number of runs. Equal full unit counts then force every actual mate run
to be unit-free. Only the independent top ordinary component pays the uncontracted run wholes.
The result neither orders the mate's runs by their wholes nor pairs one selected derivative term. -/
theorem unit_free_mixed_run_inventory {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (d : ℕ+)
    (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (hdiag : minDiagonalIndex (cellProfile F).2 = (d : ℤ))
    (hfree : ∀ l, physicalUnitCount (actualThickerRun F d l) = 0) :
    let P := (cellProfile F).2
    let Q := (cellProfile H).2
    minPositiveRawIndex Q = (d : ℤ) ∧ minDiagonalIndex Q = (d : ℤ) ∧
      (minimumRowSites P d).card = (minimumRowSites Q d).card ∧
      (leastColumns P.xi P.zeta d).card - (minimumRowSites P d).card =
        (leastColumns Q.xi Q.zeta d).card - (minimumRowSites Q d).card ∧
      (thickerRunLabels P d).card = (thickerRunLabels Q d).card ∧
      (∀ l, physicalUnitCount (actualThickerRun H d l) = 0) ∧
      (thickerRunWholes F d).prod = (thickerRunWholes H d).prod ∧
      thickerRunWholes F d = thickerRunWholes H d := by
  dsimp only
  classical
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  let LF := thickerRunLabels P d
  let LH := thickerRunLabels Q d
  have he : P.schur = Q.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  obtain ⟨hQmin, hQdiag, htot, ha, hdet⟩ := least_data_of_unit_free_entrance he d hd hdiag
  have hminF (i j) (h : 0 < rawIndex P i j) : (d : ℤ) ≤ rawIndex P i j :=
    hd.symm.trans_le ((min_positive_raw_index_spec P).2.2 i j h)
  have hminH (i j) (h : 0 < rawIndex Q i j) : (d : ℤ) ≤ rawIndex Q i j :=
    hQmin.symm.trans_le ((min_positive_raw_index_spec Q).2.2 i j h)
  obtain ⟨GF, hGF, hpF⟩ := exists_contracted_thicker_run_layer hF d hminF
  obtain ⟨GH, hGH, hpH⟩ := exists_contracted_thicker_run_layer hH d hminH
  let f := LF.attach.val.map fun l => cellSchur (GF l)
  let g := LH.attach.val.map fun l => cellSchur (GH l)
  have hprod : Associated f.prod g.prod := hpF.symm.trans (hdet.symm ▸ hpH)
  have hcf (s : Lambda) (hs' : s ∈ f) :
      ∃ B : Diagram, IsConnectedSkew B ∧ cellSchur B = s := by
    obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hs'
    exact ⟨GF l, (hGF l).1, rfl⟩
  have hch (s : Lambda) (hs' : s ∈ g) :
      ∃ B : Diagram, IsConnectedSkew B ∧ cellSchur B = s := by
    obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hs'
    exact ⟨GH l, (hGH l).1, rfl⟩
  have hk : LF.card = LH.card := by
    have hchildren := connected_schur_multisets_eq_of_associated_products hcf hch hprod
    have hc := congrArg Multiset.card hchildren
    simp only [f, g, Multiset.card_map] at hc
    change LF.attach.card = LH.attach.card at hc
    simpa only [Finset.card_attach] using hc
  have hCF := card_cross_unit_columns_add_one P d hminF
  have hCH := card_cross_unit_columns_add_one Q d hminH
  have hcross : (crossUnitColumns P d).card = (crossUnitColumns Q d).card := by
    change (thickerRunLabels P d).card = (thickerRunLabels Q d).card at hk
    omega
  have hfreeF := (thicker_runs_unit_free_iff_cross_units hF d).mp hfree
  have hunit : (unitColumns P).card = (unitColumns Q).card := by
    rw [card_unitColumns, card_unitColumns]
    exact physical_unit_count_eq_of_full_eq hF hH hs
  have hfreeH : ∀ l, physicalUnitCount (actualThickerRun H d l) = 0 := by
    apply (thicker_runs_unit_free_iff_cross_units hH d).mpr
    symm
    apply Finset.eq_of_subset_of_card_le (cross_unit_columns_subset Q d)
    rw [← hunit, hfreeF, hcross]
  have hTopF := ordinary_top_eq_uncontracted_runs hF d hminF hfree
  have hTopH := ordinary_top_eq_uncontracted_runs hH d hminH hfreeH
  rw [← ha] at hTopH
  have hwhole := thicker_run_wholes_eq_of_ordinary_top_products hF hH hs d _ hTopF hTopH
  exact ⟨hQmin, hQdiag, ha, by rw [htot, ha], hk, hfreeH, congrArg Multiset.prod hwhole, hwhole⟩

end SkewAreaInduction
