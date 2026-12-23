/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.RibbonBridge
import SkewRibbonThickening.EndMarks
import SkewRibbonCoarsenings.CompositionProduct

/-!
# Ribbon placement by cut counts

The number of proper prefix cuts passed gives the row of a ribbon cell.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings

/-- The number of proper cuts at or before offset `j` from the northeast end. -/
def ribbonCutCount (S : Finset ℕ) (j : ℕ) : ℕ := (S.filter (· ≤ j)).card

/-- The proper cuts are exactly the positive partial sums before the last part. -/
theorem partsCuts_image_pSum (β : List ℕ) :
    partsCuts β = (Finset.range (β.length - 1)).image (fun i => pSum β (i + 1)) := by
  induction β with
  | nil => simp
  | cons a β ih =>
    rcases β with _ | ⟨b, β⟩
    · simp
    rw [partsCuts_cons (l := b :: β) a (by simp), ih]
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, List.length_cons,
      Nat.add_sub_cancel, pSum_cons_succ]
    constructor
    · rintro (rfl | ⟨y, ⟨j, hj, rfl⟩, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨j + 1, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => simp
      | succ j => exact Or.inr ⟨pSum (b :: β) (j + 1), ⟨j, by omega, rfl⟩, rfl⟩

private theorem pSum_range_inj {β : List ℕ} (hβ : IsParts β) :
    Set.InjOn (fun i => pSum β (i + 1)) ↑(Finset.range (β.length - 1)) := by
  intro i hi j hj he
  change pSum β (i + 1) = pSum β (j + 1) at he
  have hi' := Finset.mem_range.mp (show i ∈ Finset.range (β.length - 1) from hi)
  have hj' := Finset.mem_range.mp (show j ∈ Finset.range (β.length - 1) from hj)
  rcases lt_trichotomy i j with h | h | h
  · have := pSum_add_le β hβ (show i + 1 ≤ j + 1 by omega) (show j + 1 ≤ β.length by omega)
    omega
  · exact h
  · have := pSum_add_le β hβ (show j + 1 ≤ i + 1 by omega) (show i + 1 ≤ β.length by omega)
    omega

theorem partsCuts_card (β : List ℕ) (hβ : IsParts β) :
    (partsCuts β).card = β.length - 1 := by
  rw [partsCuts_image_pSum, Finset.card_image_of_injOn (pSum_range_inj hβ), Finset.card_range]

/-- A cell between successive prefix sums lies below exactly the preceding cuts. -/
theorem ribbonCutCount_partsCuts {β : List ℕ} (hβ : IsParts β) {i x : ℕ}
    (hi : i < β.length) (hlo : pSum β i ≤ x) (hhi : x < pSum β (i + 1)) :
    ribbonCutCount (partsCuts β) x = i := by
  have hset : (partsCuts β).filter (· ≤ x) = (Finset.range i).image (fun j => pSum β (j + 1)) := by
    rw [partsCuts_image_pSum]
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hy⟩
      refine ⟨j, ?_, rfl⟩
      by_contra! hji
      have := pSum_add_le β hβ (show i + 1 ≤ j + 1 by omega) (show j + 1 ≤ β.length by omega)
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, by omega, rfl⟩, ?_⟩
      have := pSum_add_le β hβ (show j + 1 ≤ i by omega) (show i ≤ β.length by omega)
      omega
  unfold ribbonCutCount
  rw [hset, Finset.card_image_of_injOn ((pSum_range_inj hβ).mono ?_), Finset.card_range]
  intro j hj
  exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (show j ∈ Finset.range i from hj); omega)

private theorem filter_scaled_cuts (S : Finset ℕ) {d a b : ℕ} (hb : b < d) :
    ((S.image (d * ·)).filter (· ≤ a * d + b)) = (S.filter (· ≤ a)).image (d * ·) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h⟩
    refine ⟨k, ⟨hk, ?_⟩, rfl⟩
    by_contra! hka
    have hm := Nat.mul_le_mul_left d (show a + 1 ≤ k by omega)
    nlinarith
  · rintro ⟨k, ⟨hk, hka⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, by have := Nat.mul_le_mul_left d hka; nlinarith⟩

private theorem block_disjoint {d : ℕ} {S : Finset ℕ} (hS : IsCutSet d S) :
    Set.PairwiseDisjoint Set.univ (fun j : ℕ => S.image (j * d + ·)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hy
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_Ioo.mp (hS hu)
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_Ioo.mp (hS hv)
  rcases lt_or_gt_of_ne hij with h | h
  · have := Nat.mul_le_mul_right d (show i + 1 ≤ j by omega)
    nlinarith
  · have := Nat.mul_le_mul_right d (show j + 1 ≤ i by omega)
    nlinarith

private theorem filter_internal_cuts {m d a b : ℕ} (ha : a < m) (hb : b < d)
    (S : Finset ℕ) (hS : IsCutSet d S) :
    ((Finset.range m).biUnion (fun j => S.image (j * d + ·))).filter (· ≤ a * d + b) =
      ((Finset.range a).biUnion (fun j => S.image (j * d + ·))) ∪
        (S.filter (· ≤ b)).image (a * d + ·) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨j, hj, u, hu, rfl⟩, h⟩
    rcases lt_trichotomy j a with hja | rfl | haj
    · exact Or.inl ⟨j, hja, u, hu, rfl⟩
    · exact Or.inr ⟨u, ⟨hu, by omega⟩, rfl⟩
    · have := Nat.mul_le_mul_right d (show a + 1 ≤ j by omega)
      exact False.elim (by nlinarith)
  · rintro (⟨j, hj, u, hu, rfl⟩ | ⟨u, ⟨hu, hub⟩, rfl⟩)
    · refine ⟨⟨j, by omega, u, hu, rfl⟩, ?_⟩
      have hu' := (Finset.mem_Ioo.mp (hS hu)).2
      have := Nat.mul_le_mul_right d (show j + 1 ≤ a by omega)
      nlinarith
    · exact ⟨⟨a, ha, u, hu, rfl⟩, by omega⟩

/-- Counting cuts in a product prefix separates the completed blocks, the outer seams,
and the current block. -/
theorem ribbonCutCount_compCuts {m d a b : ℕ} (ha : a < m) (hb : b < d)
    (A S : Finset ℕ) (hS : IsCutSet d S) :
    ribbonCutCount (compCuts m A d S) (a * d + b) =
      a * S.card + ribbonCutCount A a + ribbonCutCount S b := by
  have hd : 0 < d := by omega
  have hseam : Disjoint (A.image (d * ·))
      ((Finset.range m).biUnion (fun j => S.image (j * d + ·))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hix⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hz⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hz
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_Ioo.mp (hS hu)
    rcases le_or_gt i j with h | h
    · have := Nat.mul_le_mul_right d h
      nlinarith
    · have := Nat.mul_le_mul_right d (show j + 1 ≤ i by omega)
      nlinarith
  have hblocks : Disjoint ((Finset.range a).biUnion (fun j => S.image (j * d + ·)))
      ((S.filter (· ≤ b)).image (a * d + ·)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp (block_disjoint hS (Set.mem_univ _) (Set.mem_univ _)
      (show j ≠ a by have := Finset.mem_range.mp hj; omega)) hx'
      (Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, hu'⟩)
  have hs (X : Finset ℕ) : (X.image (d * ·)).card = X.card :=
    Finset.card_image_of_injective _ (fun x y h => by
      rcases lt_trichotomy x y with hxy | hxy | hyx
      · exact False.elim ((Nat.mul_lt_mul_of_pos_left hxy hd).ne h)
      · exact hxy
      · exact False.elim ((Nat.mul_lt_mul_of_pos_left hyx hd).ne h.symm))
  have ht (j : ℕ) (X : Finset ℕ) : (X.image (j * d + ·)).card = X.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  unfold ribbonCutCount compCuts
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hseam.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    filter_scaled_cuts _ hb, filter_internal_cuts ha hb S hS,
    Finset.card_union_of_disjoint hblocks, hs, ht]
  rw [Finset.card_biUnion (by
    intro i _ j _ hij
    exact block_disjoint hS (Set.mem_univ i) (Set.mem_univ j) hij)]
  simp only [ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change (A.filter (· ≤ a)).card + (a * S.card + (S.filter (· ≤ b)).card) =
    a * S.card + (A.filter (· ≤ a)).card + (S.filter (· ≤ b)).card
  ac_rfl

/-- The coordinate of a ribbon cell indexed by its distance in content from the northeast end. -/
def ribbonCellAt (β : List ℕ) (j : ℕ) : ℤ × ℤ :=
  let a : ℤ := ribbonCutCount (partsCuts β) j
  (a, a + β.sum - 1 - j)

theorem ribbonCellAt_content (β : List ℕ) (j : ℕ) :
    content (ribbonCellAt β j) = (β.sum : ℤ) - 1 - j := by
  unfold ribbonCellAt content
  dsimp
  omega

private theorem ribbonCell_cases {n : ℕ} (P : Profile n) (hg : ∀ i, P.g i = 0)
    {x : ℤ × ℤ} (hx : x ∈ P.cells) :
    ∃ j < (rowWord P).sum, x = ribbonCellAt (rowWord P) j := by
  obtain ⟨a,b⟩ := x
  obtain ⟨i, hr, hl, hh⟩ := Profile.mem_cells.mp hx
  rw [(ribbon_beta P hg).2] at hl
  rw [(ribbon_beta P hg).1] at hh
  have hpre₁ := pSum_le_sum (rowWord P) i.val
  have hpre₂ := pSum_le_sum (rowWord P) (i.val + 1)
  simp only [Nat.cast_sub hpre₁, Nat.cast_sub hpre₂] at hl hh
  let j : ℕ := ((rowWord P).sum - 1 - (b - a) : ℤ).toNat
  have hj : (j : ℤ) = (rowWord P).sum - 1 - (b - a) := Int.toNat_of_nonneg (by omega)
  have hi : i.val < (rowWord P).length := by simpa [rowWord] using i.isLt
  have hcut := ribbonCutCount_partsCuts (rowWord_pos P) hi (x := j) (by omega) (by omega)
  refine ⟨j, by omega, ?_⟩
  unfold ribbonCellAt
  rw [hcut]
  exact Prod.ext hr.symm (by dsimp; omega)

theorem ribbonCellAt_mem {n : ℕ} (P : Profile n) (hg : ∀ i, P.g i = 0)
    {j : ℕ} (hj : j < (rowWord P).sum) : ribbonCellAt (rowWord P) j ∈ P.cells := by
  have hxb : P.xi 0 = ((rowWord P).sum : ℤ) := by
    simpa using congrFun (ribbon_beta P hg).1 0
  have ht : ((0 : ℤ), P.xi 0 - 1) ∈ P.cells := by
    apply (P.mem_cells_fin 0 _).mpr
    have h := P.xi_sub_zeta 0
    have hp := P.r_pos 0
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    omega
  have hp := contents_interval_of_edgeConnected P.isEdgeConnected_cells
    ((n : ℤ), (n : ℤ)) P.mem_cells_diag ((0 : ℤ), P.xi 0 - 1) ht
    ((rowWord P).sum - 1 - j) (by
      rw [Finset.mem_Icc]
      change (n : ℤ) - n ≤ (rowWord P).sum - 1 - j ∧
        ((rowWord P).sum : ℤ) - 1 - j ≤ P.xi 0 - 1 - 0
      omega)
  obtain ⟨a, ha⟩ := mem_contents_iff.mp hp
  obtain ⟨i, _, hi⟩ := ribbonCell_cases P hg ha
  have he := congrArg content hi
  rw [content_mk_add, ribbonCellAt_content] at he
  have : i = j := by omega
  subst i
  rwa [← hi]

private theorem ribbonOfWord_zero_gap (β : List ℕ) (hβ : IsParts β) (hne : β ≠ []) :
    ∀ i, (ribbonOfWord β hβ hne).2.g i = 0 := by
  cases β with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => intro i; rfl

/-- Width-zero marked placement is exactly the word composition, in canonical row coordinates
up to the translation that brings the top row to row zero. -/
theorem ribbon_placement {n k : ℕ} (P : Profile n) (A : Profile k)
    (hP : ∀ j, P.g j = 0) (hA : ∀ j, A.g j = 0) :
    ∃ (q : ℕ) (Q : Profile q) (u : ℤ × ℤ),
      rowWord Q = SkewRibbonCoarsenings.compose (rowWord A) (rowWord P) ∧
      (∀ j, Q.g j = 0) ∧ (endMark P 0).compose A.cells = translate u Q.cells := by
  let α := rowWord A
  let β := rowWord P
  let γ := SkewRibbonCoarsenings.compose α β
  let m := α.sum
  let d := β.sum
  have hα : IsParts α := rowWord_pos A
  have hβ : IsParts β := rowWord_pos P
  have hα0 : α ≠ [] := by simp [α, rowWord]
  have hβ0 : β ≠ [] := by simp [β, rowWord]
  have hd : 0 < d := sum_pos_of_ne_nil hβ hβ0
  have hγ : IsParts γ := isParts_compose hβ
  have hγ0 : γ ≠ [] := compose_ne_nil hα0 hβ0 hα
  let CQ := ribbonOfWord γ hγ hγ0
  let Q := CQ.2
  let shift : ℤ := -((m : ℤ) - 1) * n
  let u : ℤ × ℤ := (shift, shift)
  have hQ : rowWord Q = γ := rowWord_ribbonOfWord _ _ _
  have hQgap : ∀ j, Q.g j = 0 := ribbonOfWord_zero_gap _ _ _
  refine ⟨CQ.1, Q, u, hQ, hQgap, ?_⟩
  let ω := endMark P 0
  have hperiod : ω.period = (d : ℤ) := by
    change (endMark P 0).period = _
    rw [endMark_period]
    simpa [d, β] using congrFun (ribbon_beta P hP).1 0
  have hE : ω.E = P.cells := rfl
  have hCuts : partsCuts γ = compCuts m (partsCuts α) d (partsCuts β) :=
    partsCuts_compose_eq hα hβ0
  have hCard : (partsCuts β).card = n := by
    rw [partsCuts_card _ hβ]
    simp [β, rowWord]
  have hWeight : γ.sum = m * d := sum_compose _ _
  have hstep {a b : ℕ} (ha : a < m) (hb : b < d) :
      ribbonCellAt β b + ω.origin A.cells (ribbonCellAt α a) =
        ribbonCellAt γ (a * d + b) + u := by
    let x := ribbonCellAt β b + ω.origin A.cells (ribbonCellAt α a)
    let y := ribbonCellAt γ (a * d + b) + u
    have hf : x.1 = y.1 := by
      have hcount := ribbonCutCount_compCuts ha hb (partsCuts α) (partsCuts β)
        (partsCuts_isCutSet hβ)
      rw [hCard, ← hCuts] at hcount
      have hrow (z : ℤ × ℤ) : (ω.origin A.cells z).1 = z.1 - content z * n := by
        change content z * (-(n : ℤ)) + z.1 * 1 = _
        ring
      dsimp only [x, y, Prod.fst_add]
      rw [hrow, ribbonCellAt_content]
      change (ribbonCutCount (partsCuts β) b : ℤ) +
        ((ribbonCutCount (partsCuts α) a : ℤ) - ((m : ℤ) - 1 - a) * n) =
          (ribbonCutCount (partsCuts γ) (a * d + b) : ℤ) + shift
      rw [hcount]
      push_cast
      dsimp [shift]
      ring
    have hc : content x = content y := by
      dsimp only [x, y]
      rw [content_add, content_add, MarkedInner.content_origin, hperiod,
        ribbonCellAt_content, ribbonCellAt_content, ribbonCellAt_content, hWeight]
      have hu : content u = 0 := sub_self _
      rw [hu, add_zero]
      change (d : ℤ) - 1 - b + ((m : ℤ) - 1 - a) * d =
        ((m * d : ℕ) : ℤ) - 1 - ((a * d + b : ℕ) : ℤ)
      simp only [Nat.cast_mul, Nat.cast_add]
      ring
    have hs : x.2 = y.2 := by
      change x.2 - x.1 = y.2 - y.1 at hc
      omega
    exact Prod.ext hf hs
  have hmixed : ¬ ω.case.IsMixed := by simp [ω, endMark, AttachCase.IsMixed]
  ext x
  rw [MarkedInner.compose_of_ordinary A.cells_nonempty hmixed, mem_translate]
  constructor
  · rintro ⟨z, hz, hx⟩
    obtain ⟨a, ha, rfl⟩ := ribbonCell_cases A hA hz
    rw [mem_translate, hE] at hx
    obtain ⟨b, hb, he⟩ := ribbonCell_cases P hP hx
    change a < m at ha
    change b < d at hb
    have hx' : x = ribbonCellAt β b + ω.origin A.cells (ribbonCellAt α a) := by
      exact eq_add_of_sub_eq he
    rw [hx', hstep ha hb, add_sub_cancel_right]
    have hlt : a * d + b < γ.sum := by
      rw [hWeight]
      have := Nat.mul_le_mul_right d (show a + 1 ≤ m by omega)
      nlinarith
    have hmem := ribbonCellAt_mem Q hQgap (j := a * d + b) (by rwa [hQ])
    rwa [hQ] at hmem
  · intro hx
    obtain ⟨j, hj, he⟩ := ribbonCell_cases Q hQgap hx
    rw [hQ, hWeight] at hj
    rw [hQ] at he
    let a := j / d
    let b := j % d
    have ha : a < m := (Nat.div_lt_iff_lt_mul hd).mpr hj
    have hb : b < d := Nat.mod_lt _ hd
    have hj' : a * d + b = j := by
      dsimp [a, b]
      simpa [mul_comm] using Nat.div_add_mod j d
    have hx' : x = ribbonCellAt β b + ω.origin A.cells (ribbonCellAt α a) := by
      rw [hstep ha hb, hj']
      exact eq_add_of_sub_eq he
    have hma : ribbonCellAt α a ∈ A.cells := ribbonCellAt_mem A hA ha
    have hmb : ribbonCellAt β b ∈ P.cells := ribbonCellAt_mem P hP hb
    refine ⟨_, hma, ?_⟩
    rw [mem_translate, hE, hx', add_sub_cancel_right]
    exact hmb

/-- Actual marked lift to the thickening of the ribbon word product. -/
theorem ribbon_placement_lift {n k : ℕ} (P : Profile n) (A : Profile k) (w : ℕ)
    (hP : ∀ j, P.g j = 0) (hA : ∀ j, A.g j = 0) :
    ∃ (q : ℕ) (Q : Profile q) (u : ℤ × ℤ),
      rowWord Q = SkewRibbonCoarsenings.compose (rowWord A) (rowWord P) ∧
      (∀ j, Q.g j = 0) ∧ (endMark P w).compose A.cells = translate u (thickening w Q).cells := by
  obtain ⟨q, Q, u, hword, hgap, h⟩ := ribbon_placement P A hP hA
  exact ⟨q, Q, u, hword, hgap, end_mark_lift_translate P w A.cells_nonempty Q u h⟩

/-- The geometric lift for words in the paper's bottom-to-top order. -/
theorem end_marks_word_lift {n k : ℕ} (P : Profile (n + 1)) (A : Profile k) (w : ℕ)
    (hw : 0 < w) (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0)
    (hP : ∀ j, P.g j = 0) (hA : ∀ j, A.g j = 0) :
    (endMark P w).IsLegal ∧
      ∃ (q : ℕ) (Q : Profile q) (u : ℤ × ℤ),
        (rowWord Q).reverse =
          SkewRibbonCoarsenings.compose (rowWord A).reverse (rowWord P).reverse ∧
        (∀ j, Q.g j = 0) ∧ (endMark P w).compose A.cells = translate u (thickening w Q).cells := by
  refine ⟨end_mark_legal P w hw hb ht hP, ?_⟩
  obtain ⟨q, Q, u, hword, hgap, hgeom⟩ := ribbon_placement_lift P A w hP hA
  exact ⟨q, Q, u, by rw [hword, compose_reverse (rowWord_pos A) (rowWord_pos P)], hgap, hgeom⟩

end SkewRibbonThickening
