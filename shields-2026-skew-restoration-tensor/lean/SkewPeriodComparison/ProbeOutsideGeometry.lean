-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeOutsideGeometry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeOutsideGeometry.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeOutsideGeometry.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeResponseMatching
import CornerGluing.SkewComponents
import CornerGluing.ComponentTranslation
import SkewGluing.OlsonHarris.Plan.MurnaghanNakayama.RibbonCells

/-!
# Geometry of the ordinary probe outside board

The bands of `eq:oo-outside` are the actual edge components of the southeast interior.
Sources index rows and sinks index columns, so a component occupies the first lower band.
-/

noncomputable section

namespace SkewPeriodComparison
namespace ProbeOutsideGeometry

open CornerGluing OutsideDeterminant Finset

private lemma component_closed {D Z : Diagram} (hZ : Z ∈ edgeComponents D)
    {x y : ℤ × ℤ} (hx : x ∈ Z) (hy : y ∈ D) (hxy : DiagReach D x y) : y ∈ Z := by
  classical
  rw [component_eq_of_mem hZ hx]
  exact mem_filter.mpr ⟨hy, hxy⟩

private lemma component_of_cell {D : Diagram} {x : ℤ × ℤ} (hx : x ∈ D) :
    ∃ Z ∈ edgeComponents D, x ∈ Z := by
  have h := hx
  rw [← biUnion_edgeComponents D, mem_biUnion] at h
  exact h

/-- Ribbon interior components rule out three cells on an original content diagonal. -/
theorem heightTwo_of_ribbon_components {n : ℕ} (P : Profile n) {D : Diagram}
    (v : ℤ × ℤ) (hD : D = translate v P.cells)
    (hR : ∀ Z ∈ edgeComponents (diagramInterior D), SkewGluing.Plan.IsRibbon Z) :
    HeightTwo P := by
  have hRn : ∀ Z ∈ edgeComponents (diagramInterior P.cells), SkewGluing.Plan.IsRibbon Z := by
    intro Z hZ
    apply (SkewGluing.Plan.MN.isRibbon_translate v).mp
    apply hR
    rw [hD, interior_translate, edgeComponents_translate]
    exact mem_image_of_mem _ hZ
  intro i j hij
  by_contra h
  have hi : (i : ℕ) < n := by have := j.isLt; omega
  have hk : (i : ℕ) + 1 < n := by have := j.isLt; omega
  let l : Fin n := ⟨i, hi⟩
  let k : Fin n := ⟨(i : ℕ) + 1, hk⟩
  have hl : l.castSucc = i := Fin.ext rfl
  have hkj : (i : ℕ) + 2 ≤ j := hij
  have hξ := xi_le_of_le (P := P) (i := k.succ) (j := j) (by
    change (i : ℕ) + 1 + 1 ≤ j
    omega)
  have hζ := P.zeta_add_antitone (show i ≤ k.castSucc from Fin.le_iff_val_le_val.mpr (by
    simp [k]))
  have hξ' := xi_lt_of_lt (P := P) (i := l.succ) (j := k.succ) (by simp [l, k])
  have hlval : (l : ℤ) = (i : ℤ) := rfl
  have hkval : (k : ℤ) = (i : ℤ) + 1 := by simp [k]
  let b := P.zeta i + (i : ℕ)
  let x : ℤ × ℤ := ((l : ℕ), b)
  let y : ℤ × ℤ := ((k : ℕ), b + 1)
  have hx : x ∈ diagramInterior P.cells := by
    change ((l : ℤ), b) ∈ diagramInterior P.cells
    rw [P.mem_interior_cells]
    refine ⟨l, rfl, ?_, ?_⟩
    · rw [hl, hlval]
    · rw [hlval]
      dsimp only [b]
      omega
  have hy : y ∈ diagramInterior P.cells := by
    change ((k : ℤ), b + 1) ∈ diagramInterior P.cells
    rw [P.mem_interior_cells]
    refine ⟨k, rfl, ?_, ?_⟩
    · have hζ' : P.zeta k.castSucc + (k : ℤ) ≤ b := by
        change P.zeta k.castSucc + (k.castSucc : ℤ) ≤ P.zeta i + (i : ℤ) at hζ
        simpa only [b, Fin.val_castSucc] using hζ
      omega
    · rw [hkval]
      dsimp only [b]
      omega
  obtain ⟨Z, hZ, hxZ⟩ := component_of_cell hx
  have hreach := P.isSkew_cells.interior.reach_of_le hx hy (by simp [x, y, l, k])
    (by simp [x, y])
  have hyZ := component_closed hZ hxZ hy hreach
  have hc : SkewGluing.content x = SkewGluing.content y := by
    simp [SkewGluing.content, x, y, l, k]
  have hxy := SkewGluing.Plan.MN.isRibbon_injOn_content (hRn Z hZ) hxZ hyZ hc
  have hr := congrArg Prod.fst hxy
  simp [x, y, l, k] at hr

private lemma interior_row {n : ℕ} (P : Profile n) {x : ℤ × ℤ}
    (hx : x ∈ diagramInterior P.cells) :
    ∃ i : Fin n, (i : ℤ) = x.1 ∧ P.zeta i.castSucc ≤ content x ∧ content x < P.xi i.succ := by
  obtain ⟨a, b⟩ := x
  obtain ⟨i, hi, h1, h2⟩ := (P.mem_interior_cells a b).mp hx
  refine ⟨i, hi, ?_, ?_⟩ <;> simp only [content] <;> omega

private lemma interior_order {n : ℕ} {P : Profile n} (hH : HeightTwo P) {i j : Fin n}
    (h : (i : ℕ) < j) : P.xi j.succ ≤ P.zeta i.castSucc :=
  hH i.castSucc j.succ (by simp; omega)

/-- Under height two the content index recovers the actual interior cell. -/
theorem interior_content_injOn {n : ℕ} {P : Profile n} (hH : HeightTwo P) :
    Set.InjOn content (diagramInterior P.cells : Set (ℤ × ℤ)) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, hxl, hxr⟩ := interior_row P hx
  obtain ⟨j, hj, hyl, hyr⟩ := interior_row P hy
  have hij : (i : ℕ) = j := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have := interior_order hH (i := i) (j := j) h
      omega
    · have := interior_order hH (i := j) (j := i) h
      omega
  have ha : x.1 = y.1 := by omega
  exact Prod.ext ha (by unfold content at hxy; omega)

/-- Consecutive occupied interior contents are adjacent; at a change of row the step is north. -/
theorem interior_adj_of_content_succ {n : ℕ} {P : Profile n} (hH : HeightTwo P)
    {x y : ℤ × ℤ} (hx : x ∈ diagramInterior P.cells) (hy : y ∈ diagramInterior P.cells)
    (hxy : content y = content x + 1) :
    (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
      (y.1 + 1 = x.1 ∧ y.2 = x.2 ∧ content y ∈ xiSet P ∩ zetaSet P) := by
  obtain ⟨i, hi, hxl, hxr⟩ := interior_row P hx
  obtain ⟨j, hj, hyl, hyr⟩ := interior_row P hy
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · have := interior_order hH (i := i) (j := j) hij
    omega
  · left
    have ha : y.1 = x.1 := by omega
    exact ⟨ha, by unfold content at hxy; omega⟩
  · right
    have hsep := interior_order hH (i := j) (j := i) hij
    have hβ : P.xi i.succ = content y ∧ P.zeta j.castSucc = content y := by omega
    have hji : (i : ℕ) = (j : ℕ) + 1 := by
      by_contra h
      let k : Fin (n + 1) := ⟨(j : ℕ) + 2, by have := i.isLt; omega⟩
      have hk := hH j.castSucc k (by simp [k])
      have hk' := xi_lt_of_lt (P := P) (i := k) (j := i.succ) (by simp [k]; omega)
      omega
    refine ⟨by omega, ?_, ?_⟩
    · unfold content at hxy
      omega
    · exact mem_inter.mpr ⟨mem_image.mpr ⟨i.succ, mem_univ _, hβ.1⟩,
        mem_image.mpr ⟨j.castSucc, mem_univ _, hβ.2⟩⟩

private lemma interior_adjacency {n : ℕ} {P : Profile n} (hH : HeightTwo P)
    {x y : ℤ × ℤ} (hx : x ∈ diagramInterior P.cells) (hy : y ∈ diagramInterior P.cells)
    (hxy : content y = content x + 1) : CellAdj x y := by
  rcases interior_adj_of_content_succ hH hx hy hxy with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;>
    rw [cellAdj_iff] <;> omega

private lemma component_content {n : ℕ} {P : Profile n} {Z : Diagram}
    (hZ : Z ∈ edgeComponents (diagramInterior P.cells)) {x : ℤ} :
    x ∈ contents Z ↔ minContent Z ≤ x ∧ x ≤ maxContent Z :=
  HasDiagonalShape.mem_contents_iff
    (hasDiagonalShape_of_isConnectedSkew (isConnectedSkew_component P.isSkew_cells.interior hZ))

private lemma same_component_of_contents_close {n : ℕ} {P : Profile n} (hH : HeightTwo P)
    {A B : Diagram} (hA : A ∈ edgeComponents (diagramInterior P.cells))
    (hB : B ∈ edgeComponents (diagramInterior P.cells)) {x y : ℤ}
    (hx : x ∈ contents A) (hy : y ∈ contents B) (hxy : x = y ∨ y = x + 1) : A = B := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  have hp' := component_subset hA hp
  have hq' := component_subset hB hq
  have hqA : q ∈ A := by
    rcases hxy with h | h
    · rwa [← interior_content_injOn hH hp' hq' h]
    · exact component_closed hA hp hq'
        (Relation.ReflTransGen.single ⟨hp', hq', interior_adjacency hH hp' hq' h⟩)
  exact (component_eq_of_mem hA hqA).trans (component_eq_of_mem hB hq).symm

private lemma first_lt_last {n : ℕ} {P : Profile n} {Z : Diagram}
    (hZ : Z ∈ edgeComponents (diagramInterior P.cells)) : minContent Z < maxContent Z + 1 :=
  by have := minContent_le (maxContent_mem (isEdgeConnected_component hZ).1); omega

private lemma band_strict_gap {n : ℕ} {P : Profile n} (hH : HeightTwo P)
    {A B : Diagram} (hA : A ∈ edgeComponents (diagramInterior P.cells))
    (hB : B ∈ edgeComponents (diagramInterior P.cells))
    (hab : minContent A < minContent B) : maxContent A + 1 < minContent B := by
  have hB0 := minContent_mem (isEdgeConnected_component hB).1
  have hA1 := maxContent_mem (isEdgeConnected_component hA).1
  have hne : A ≠ B := fun h => (lt_irrefl _) (h ▸ hab)
  by_contra h
  by_cases he : minContent B ≤ maxContent A
  · have hA0 := (component_content hA).mpr ⟨hab.le, he⟩
    exact hne (same_component_of_contents_close hH hA hB hA0 hB0 (Or.inl rfl))
  · exact hne (same_component_of_contents_close hH hA hB hA1 hB0 (Or.inr (by omega)))

private lemma interior_content_bounds {n : ℕ} {P : Profile n} {x : ℤ × ℤ}
    (hx : x ∈ diagramInterior P.cells) : 0 < content x ∧ content x + 1 < P.xi 0 := by
  obtain ⟨i, -, h1, h2⟩ := interior_row P hx
  have hz := zeta_lt_of_lt (P := P) (i := i.castSucc) (j := Fin.last n) (by
    exact i.isLt)
  have hr := xi_lt_of_lt (P := P) (i := 0) (j := i.succ) (by simp)
  rw [P.zeta_last] at hz
  omega

private lemma band_bounds {n : ℕ} {P : Profile n} {Z : Diagram}
    (hZ : Z ∈ edgeComponents (diagramInterior P.cells)) :
    0 < minContent Z ∧ maxContent Z + 1 < P.xi 0 := by
  have h := (isEdgeConnected_component hZ).1
  obtain ⟨x, hx, he⟩ := mem_image.mp (minContent_mem h)
  obtain ⟨y, hy, he'⟩ := mem_image.mp (maxContent_mem h)
  rw [← he, ← he']
  exact ⟨(interior_content_bounds (component_subset hZ hx)).1,
    (interior_content_bounds (component_subset hZ hy)).2⟩

private lemma interiorContent_of_component {n : ℕ} {P : Profile n} {Z : Diagram}
    (hZ : Z ∈ edgeComponents (diagramInterior P.cells)) {x : ℤ} (hx : x ∈ contents Z) :
    InteriorContent P x := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  exact (interiorContent_iff _).mpr ⟨p, component_subset hZ hp, rfl⟩

private lemma interiorContent_component {n : ℕ} {P : Profile n} {x : ℤ}
    (hx : InteriorContent P x) :
    ∃ Z ∈ edgeComponents (diagramInterior P.cells), x ∈ contents Z := by
  obtain ⟨p, hp, rfl⟩ := (interiorContent_iff _).mp hx
  obtain ⟨Z, hZ, hpZ⟩ := component_of_cell hp
  exact ⟨Z, hZ, content_mem_contents hpZ⟩

/-- A content entering the height-two band is the least content of an actual interior component. -/
theorem band_enters {n : ℕ} {P : Profile n} (hH : HeightTwo P) (x : ℤ) :
    (InteriorContent P x ∧ ¬ InteriorContent P (x - 1)) ↔
      x ∈ (edgeComponents (diagramInterior P.cells)).image minContent := by
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨Z, hZ, hxZ⟩ := interiorContent_component hx
    obtain ⟨h1, h2⟩ := (component_content hZ).mp hxZ
    have he : minContent Z = x := by
      by_contra h
      exact hn (interiorContent_of_component hZ ((component_content hZ).mpr ⟨by omega, by omega⟩))
    exact mem_image.mpr ⟨Z, hZ, he⟩
  · rintro hx
    obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hx
    have hz := minContent_mem (isEdgeConnected_component hZ).1
    refine ⟨interiorContent_of_component hZ hz, ?_⟩
    intro hn
    obtain ⟨Z', hZ', h⟩ := interiorContent_component hn
    have e := same_component_of_contents_close hH hZ' hZ h hz (Or.inr (by omega))
    subst Z'
    have := minContent_le h
    omega

/-- The first content after a height-two band is one past an actual component's last content. -/
theorem band_exits {n : ℕ} {P : Profile n} (hH : HeightTwo P) (x : ℤ) :
    (InteriorContent P (x - 1) ∧ ¬ InteriorContent P x) ↔
      x ∈ (edgeComponents (diagramInterior P.cells)).image (fun Z => maxContent Z + 1) := by
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨Z, hZ, hxZ⟩ := interiorContent_component hx
    obtain ⟨h1, h2⟩ := (component_content hZ).mp hxZ
    have he : maxContent Z + 1 = x := by
      by_contra h
      exact hn (interiorContent_of_component hZ ((component_content hZ).mpr ⟨by omega, by omega⟩))
    exact mem_image.mpr ⟨Z, hZ, he⟩
  · rintro hx
    obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hx
    have hz := maxContent_mem (isEdgeConnected_component hZ).1
    refine ⟨by simpa using interiorContent_of_component hZ hz, ?_⟩
    intro hn
    obtain ⟨Z', hZ', h⟩ := interiorContent_component hn
    have e := same_component_of_contents_close hH hZ hZ' hz h (Or.inr rfl)
    subst Z'
    have := le_maxContent h
    omega

private def NorthAt (D : Diagram) (x : ℤ) : Prop :=
  ∃ a b : ℤ, (a, b) ∈ D ∧ (a + 1, b) ∈ D ∧ b - a = x

private lemma northAt_translate {D : Diagram} (v : ℤ × ℤ) (x : ℤ) :
    NorthAt (translate v D) (x + content v) ↔ NorthAt D x := by
  unfold NorthAt
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rw [mem_translate] at ha hb
    change (a - v.1, b - v.2) ∈ D at ha
    change (a + 1 - v.1, b - v.2) ∈ D at hb
    refine ⟨a - v.1, b - v.2, ha, ?_, ?_⟩
    · rw [show a - v.1 + 1 = a + 1 - v.1 by omega]
      exact hb
    · unfold content at h
      omega
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a + v.1, b + v.2, ?_, ?_, ?_⟩
    · rw [mem_translate]
      change ((a + v.1) - v.1, (b + v.2) - v.2) ∈ D
      simpa only [add_sub_cancel_right] using ha
    · rw [mem_translate]
      change ((a + v.1 + 1) - v.1, (b + v.2) - v.2) ∈ D
      convert hb using 2 <;> omega
    · unfold content
      omega

private lemma cut_of_interior_north {n : ℕ} {P : Profile n} (hH : HeightTwo P)
    {Z : Diagram} (hZ : Z ∈ edgeComponents (diagramInterior P.cells)) {k : ℤ}
    (hN : NorthAt Z k) : k ∈ xiSet P ∩ zetaSet P := by
  obtain ⟨a, b, h1, h2, h⟩ := hN
  have hsucc : content (a, b) = content (a + 1, b) + 1 := by simp [content]; omega
  rcases interior_adj_of_content_succ hH (component_subset hZ h2)
    (component_subset hZ h1) hsucc with ⟨ha, -⟩ | ⟨-, -, hk⟩
  · simp at ha
  · exact h ▸ hk

private lemma interior_cut_north {n : ℕ} {P : Profile n} (hH : HeightTwo P)
    {Z : Diagram} (hZ : Z ∈ edgeComponents (diagramInterior P.cells)) {k : ℤ}
    (hl : minContent Z < k) (hr : k < maxContent Z + 1)
    (hk : k ∈ xiSet P ∩ zetaSet P) : NorthAt Z k := by
  have hl' := (component_content hZ).mpr (show minContent Z ≤ k - 1 ∧ k - 1 ≤ maxContent Z by omega)
  have hr' := (component_content hZ).mpr (show minContent Z ≤ k ∧ k ≤ maxContent Z by omega)
  obtain ⟨⟨a, b⟩, hp, hpC⟩ := mem_image.mp hl'
  obtain ⟨⟨a', b'⟩, hq, hqC⟩ := mem_image.mp hr'
  have hp' := component_subset hZ hp
  have hq' := component_subset hZ hq
  have hsucc : content (a', b') = content (a, b) + 1 := by omega
  rcases interior_adj_of_content_succ hH hp' hq' hsucc with ⟨ha, hb⟩ | ⟨ha, hb, -⟩
  · obtain ⟨i, hi, h1, h2⟩ := interior_row P hp'
    obtain ⟨j, hj, h3, h4⟩ := interior_row P hq'
    have hij : j = i := Fin.ext (by simp only at ha hi hj; omega)
    subst j
    obtain ⟨l, -, hl⟩ := mem_image.mp (mem_inter.mp hk).2
    have hk1 : P.zeta i.castSucc < k := by omega
    have hk2 : k < P.xi i.succ := by omega
    rcases Nat.lt_or_ge (l : ℕ) (i : ℕ) with hli | hil
    · have h := hH l i.succ (by simp; omega)
      omega
    · have h := zeta_le_of_le (P := P) (i := i.castSucc) (j := l) (by simpa using hil)
      omega
  · have he : (a' + 1, b') = (a, b) := Prod.ext ha hb
    exact ⟨a', b', hq, he.symm ▸ hp, hqC⟩

private lemma ribbonProfile_g_zero {n : ℕ} (Q : Profile n)
    (hinj : Set.InjOn content (Q.cells : Set (ℤ × ℤ))) : ∀ j, Q.g j = 0 := by
  intro j
  by_contra hn
  let c := Q.zeta j.castSucc
  have hg := Q.xi_succ_sub_zeta_castSucc j
  have hζ := zeta_le_of_le (P := Q) (i := j.castSucc) (j := j.succ) (by simp)
  have hξ := zeta_lt_xi (P := Q) j.castSucc
  have hp : ((j.castSucc : ℤ), c + (j.castSucc : ℤ)) ∈ Q.cells := by
    rw [Q.mem_cells_fin]
    constructor <;> dsimp only [c] <;> omega
  have hq : ((j.succ : ℤ), c + (j.succ : ℤ)) ∈ Q.cells := by
    rw [Q.mem_cells_fin]
    constructor <;> dsimp only [c] <;> omega
  have he := hinj hp hq (by simp [content])
  have hf := congrArg Prod.fst he
  simp at hf

private lemma ribbon_cut_iff_north {n : ℕ} (Q : Profile n) (hg : ∀ i, Q.g i = 0) (k : ℤ) :
    k ∈ xiSet Q ∩ zetaSet Q ↔ NorthAt Q.cells k := by
  constructor
  · intro hk
    obtain ⟨i, -, hi⟩ := mem_image.mp (mem_inter.mp hk).1
    obtain ⟨j, -, hj⟩ := mem_image.mp (mem_inter.mp hk).2
    have hkn : 0 < k := hi ▸ Q.xi_pos i
    have hjn : (j : ℕ) < n := by
      by_contra h
      have he : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
      rw [he, Q.zeta_last] at hj
      omega
    let l : Fin n := ⟨(j : ℕ), hjn⟩
    have hl : l.castSucc = j := Fin.ext rfl
    have hxi := Q.xi_succ_sub_zeta_castSucc l
    rw [hg, hl] at hxi
    have hxi' : Q.xi l.succ = k := by omega
    have ha : ((l.castSucc : ℤ), k + (l.castSucc : ℤ)) ∈ Q.cells := by
      rw [Q.mem_cells_fin, hl]
      have hx := zeta_lt_xi (P := Q) j
      omega
    have hb : ((l.succ : ℤ), k + (l.castSucc : ℤ)) ∈ Q.cells := by
      rw [Q.mem_cells_fin, hxi']
      have hz := zeta_lt_of_lt (P := Q) (i := l.castSucc) (j := l.succ) (by simp)
      rw [hl, hj] at hz
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at *
      omega
    refine ⟨(l.castSucc : ℤ), k + (l.castSucc : ℤ), ha, ?_, by omega⟩
    simpa using hb
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨i, hi, h1, -⟩ := Q.mem_cells.mp ha
    obtain ⟨j, hj, -, h2⟩ := Q.mem_cells.mp hb
    have hn : (i : ℕ) < n := by have := j.isLt; omega
    let l : Fin n := ⟨(i : ℕ), hn⟩
    have hli : l.castSucc = i := Fin.ext rfl
    have hlj : l.succ = j := Fin.ext (by simp [l]; omega)
    have hξ := Q.xi_succ_sub_zeta_castSucc l
    rw [hg, hli, hlj] at hξ
    have hk : Q.xi j = b - a ∧ Q.zeta i = b - a := by omega
    exact mem_inter.mpr ⟨mem_image.mpr ⟨j, mem_univ _, hk.1⟩,
      mem_image.mpr ⟨i, mem_univ _, hk.2⟩⟩

/-- The strip from one component's entrance to its exit has exactly that component's
unnormalized Schur function, including the sign of its top generator. -/
theorem component_strip_eq_schur {n : ℕ} {P : Profile n} (hH : HeightTwo P)
    {Z : Diagram} (hZ : Z ∈ edgeComponents (diagramInterior P.cells)) :
    stripSchur CornerGluing.hh (xiSet P ∩ zetaSet P) (minContent Z) (maxContent Z + 1) =
      SkewGluing.cellSchur Z := by
  have hconn := isConnectedSkew_component P.isSkew_cells.interior hZ
  obtain ⟨s, Q, v, hQ⟩ := hconn.exists_profile_cells
  have hQinj : Set.InjOn content (Q.cells : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    have hX : x + v ∈ Z := by rw [hQ, mem_translate]; simpa using hx
    have hY : y + v ∈ Z := by rw [hQ, mem_translate]; simpa using hy
    apply add_right_cancel (b := v)
    exact interior_content_injOn hH (component_subset hZ hX) (component_subset hZ hY)
      (by simp only [content_add, he])
  have hg := ribbonProfile_g_zero Q hQinj
  have hmin : minContent Z = content v := by
    rw [hQ, minContent_translate Q.isConnectedSkew_cells.2.1, Q.minContent_cells, zero_add]
  have hmax : maxContent Z + 1 = Q.xi 0 + content v := by
    rw [hQ, maxContent_translate Q.isConnectedSkew_cells.2.1, Q.maxContent_cells]
    omega
  have hcuts : (innerCuts (xiSet P ∩ zetaSet P) (minContent Z) (maxContent Z + 1)).image
      (fun x => x - content v) = xiSet Q ∩ zetaSet Q := by
    ext k
    constructor
    · intro hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      obtain ⟨hcut, hl, hr⟩ := mem_filter.mp hx
      have hn := interior_cut_north hH hZ hl hr hcut
      rw [hQ, show x = x - content v + content v by omega, northAt_translate] at hn
      exact (ribbon_cut_iff_north Q hg _).mpr hn
    · intro hk
      have hkn := (ribbon_cut_iff_north Q hg _).mp hk
      have hn : NorthAt Z (k + content v) := by
        rw [hQ, northAt_translate]
        exact hkn
      obtain ⟨i, -, hi⟩ := mem_image.mp (mem_inter.mp hk).1
      obtain ⟨j, -, hj⟩ := mem_image.mp (mem_inter.mp hk).2
      have h1 := Q.xi_pos i
      have h2 := zeta_lt_xi (P := Q) j
      have h3 := xi_le_of_le (P := Q) (i := 0) (j := j) (by simp)
      refine mem_image.mpr ⟨k + content v, mem_filter.mpr ⟨cut_of_interior_north hH hZ hn,
        by omega, by omega⟩, by omega⟩
  have hstrip := stripSchur_sub CornerGluing.hh
    (innerCuts (xiSet P ∩ zetaSet P) (minContent Z) (maxContent Z + 1))
    (content v) (minContent Z) (maxContent Z + 1)
  rw [hcuts, stripSchur_innerCuts, hmin, hmax, sub_self, add_sub_cancel_right,
    ← schur_of_ribbon hg] at hstrip
  rw [hmin, hmax, ← hstrip, hQ]
  change Q.schur = SkewGluing.cellSchur (SkewGluing.translate v Q.cells)
  rw [SkewGluing.cellSchur_translate,
    SkewRibbonPeriod.skewCellSchur_eq_corner Q.isSkew_cells, cellSchur_cells]

/-- A height-two profile supplies an actual outside board. Its first lower band enumerates
the actual interior component functions, with no equality hypothesis on strip entries. -/
theorem exists_board_of_heightTwo {n : ℕ} (P : Profile n) (hH : HeightTwo P)
    {D : Diagram} (hD : SkewGluing.IsConnectedSkew D) (v : ℤ × ℤ)
    (hDv : D = translate v P.cells) :
    let t := (edgeComponents (diagramInterior D)).card
    ∃ (B : ProbeOutsideBoard D (t + 1)) (Z : Fin t ≃ ↥(edgeComponents (diagramInterior D))),
      (∀ i, B.entry i.succ i.castSucc = SkewGluing.cellSchur (Z i).val) ∧
      (∀ m : ℕ, 0 < t → (∀ C ∈ edgeComponents (diagramInterior D), span C = m) →
        ∀ i, m < (B.length i : ℕ)) := by
  classical
  have hcomps : edgeComponents (diagramInterior D) =
      (edgeComponents (diagramInterior P.cells)).image (CornerGluing.translate v) := by
    rw [hDv, interior_translate, edgeComponents_translate]
  let I := edgeComponents (diagramInterior P.cells)
  let t := I.card
  have htransInj : Function.Injective (CornerGluing.translate v) :=
    fun _ _ h => CornerGluing.translate_injective v h
  have ht : (edgeComponents (diagramInterior D)).card = t := by
    rw [hcomps, card_image_of_injective _ htransInj]
  dsimp only
  rw [ht]
  let A := I.image minContent
  have hinj : Set.InjOn minContent (I : Set Diagram) := by
    intro U hU V hV h
    have hu := minContent_mem (isEdgeConnected_component hU).1
    have hv := minContent_mem (isEdgeConnected_component hV).1
    exact same_component_of_contents_close hH hU hV hu hv (Or.inl h)
  have hA : A.card = t := card_image_iff.mpr hinj
  let α := A.orderEmbOfFin hA
  have hExists (i : Fin t) : ∃ C ∈ I, minContent C = α i :=
    mem_image.mp (orderEmbOfFin_mem A hA i)
  choose Z hZ hZmin using hExists
  have hZsurj (C : Diagram) (hC : C ∈ I) : ∃ i, Z i = C := by
    have hx : minContent C ∈ A := mem_image_of_mem _ hC
    have hx' : minContent C ∈ Set.range α := by
      rw [range_orderEmbOfFin]
      exact hx
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, hinj (hZ i) hC ((hZmin i).trans hi)⟩
  have hZinj : Function.Injective Z := by
    intro a b hab
    apply α.injective
    rw [← hZmin a, ← hZmin b, hab]
  let c (i : Fin t) := minContent (Z i)
  let r (i : Fin t) := maxContent (Z i) + 1
  have hc (i : Fin t) : 0 < c i := (band_bounds (hZ i)).1
  have hr (i : Fin t) : r i < P.xi 0 := (band_bounds (hZ i)).2
  have hcr (i : Fin t) : c i < r i := first_lt_last (hZ i)
  have hgap (i j : Fin t) (h : i < j) : r i < c j :=
    band_strict_gap hH (hZ i) (hZ j) (by
      rw [hZmin, hZmin]
      exact α.strictMono h)
  let u : Fin (t + 1) → ℤ := Fin.cases 0 c
  let w : Fin (t + 1) → ℤ := Fin.lastCases (P.xi 0) r
  have hu0 : u 0 = 0 := rfl
  have hus (i : Fin t) : u i.succ = c i := by simp [u]
  have hwl : w (Fin.last t) = P.xi 0 := by simp [w]
  have hwc (i : Fin t) : w i.castSucc = r i := by simp [w]
  have hu : StrictMono u := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    let b : Fin t := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    have hb : b.succ = j := Fin.ext (by simp [b]; omega)
    rw [← hb, hus]
    by_cases h0 : (i : ℕ) = 0
    · rw [show i = 0 from Fin.ext h0, hu0]
      exact hc b
    · let a : Fin t := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
      have ha : a.succ = i := Fin.ext (by simp [a]; omega)
      rw [← ha, hus]
      exact (hcr a).trans (hgap a b (by change (a : ℕ) < b; simp [a, b]; omega))
  have hw : StrictMono w := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    let a : Fin t := ⟨i, by have := j.isLt; omega⟩
    have ha : a.castSucc = i := Fin.ext rfl
    rw [← ha, hwc]
    by_cases hlast : (j : ℕ) = t
    · rw [show j = Fin.last t from Fin.ext hlast, hwl]
      exact hr a
    · let b : Fin t := ⟨j, by have := j.isLt; omega⟩
      have hb : b.castSucc = j := Fin.ext rfl
      rw [← hb, hwc]
      exact (hgap a b (by exact hij')).trans (hcr b)
  have hU : univ.image u = zetaSet P \ xiSet P := by
    ext x
    rw [mem_sources hH, band_enters hH]
    constructor
    · rintro hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      refine Fin.cases (Or.inl hu0) (fun j => Or.inr ?_) i
      rw [hus]
      exact mem_image_of_mem _ (hZ j)
    · rintro (rfl | hx)
      · exact mem_image.mpr ⟨0, mem_univ _, hu0⟩
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hx
        obtain ⟨i, hi⟩ := hZsurj C hC
        exact mem_image.mpr ⟨i.succ, mem_univ _, (hus i).trans (congrArg minContent hi)⟩
  have hW : univ.image w = xiSet P \ zetaSet P := by
    ext x
    rw [mem_sinks hH, band_exits hH]
    constructor
    · rintro hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      refine Fin.lastCases (Or.inl hwl) (fun j => Or.inr ?_) i
      rw [hwc]
      exact mem_image_of_mem _ (hZ j)
    · rintro (rfl | hx)
      · exact mem_image.mpr ⟨Fin.last t, mem_univ _, hwl⟩
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hx
        obtain ⟨i, hi⟩ := hZsurj C hC
        exact mem_image.mpr ⟨i.castSucc, mem_univ _, (hwc i).trans
          (congrArg (fun C => maxContent C + 1) hi)⟩
  have hUc : (zetaSet P \ xiSet P).card = t + 1 := by
    rw [← hU, card_image_of_injective _ hu.injective, card_univ, Fintype.card_fin]
  have hWc : (xiSet P \ zetaSet P).card = t + 1 := by
    rw [← hW, card_image_of_injective _ hw.injective, card_univ, Fintype.card_fin]
  have eu : ⇑((zetaSet P \ xiSet P).orderEmbOfFin hUc) = u :=
    (orderEmbOfFin_unique hUc (fun i => hU ▸ mem_image_of_mem _ (mem_univ i)) hu).symm
  have ew : ⇑((xiSet P \ zetaSet P).orderEmbOfFin hWc) = w :=
    (orderEmbOfFin_unique hWc (fun i => hW ▸ mem_image_of_mem _ (mem_univ i)) hw).symm
  have hdiag (i : Fin (t + 1)) : u i < w i := by
    by_cases h0 : (i : ℕ) = 0
    · rw [show i = 0 from Fin.ext h0, hu0]
      have hpos (j : Fin (t + 1)) : 0 < w j := by
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [hwl]; exact P.xi_pos 0
        · rw [hwc]; exact (hc k).trans (hcr k)
      exact hpos _
    · let a : Fin t := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
      have ha : a.succ = i := Fin.ext (by simp [a]; omega)
      rw [← ha, hus]
      exact (hcr a).trans (by rw [← hwc]; exact hw (Fin.castSucc_lt_succ (i := a)))
  have hlower (i j : Fin (t + 1)) (hij : (j : ℕ) + 1 < i) : w j < u i := by
    let a : Fin t := ⟨j, by have := i.isLt; omega⟩
    let b : Fin t := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    have ha : a.castSucc = j := Fin.ext rfl
    have hb : b.succ = i := Fin.ext (by simp [b]; omega)
    rw [← ha, ← hb, hwc, hus]
    exact hgap a b (by change (a : ℕ) < b; simp [a, b]; omega)
  let T := xiSet P ∩ zetaSet P
  let f (i : Fin (t + 1)) : ℕ+ := ⟨(w i - u i).toNat, by have := hdiag i; omega⟩
  let S (i : Fin (t + 1)) := (innerCuts T (u i) (w i)).image (fun x => (x - u i).toNat)
  let B : ProbeOutsideBoard D (t + 1) :=
    { connected := hD
      rows := n
      profile := P
      translation := v
      diagram_eq := hDv
      sink_count := hWc
      source_count := hUc
      length := f
      cuts := S
      cuts_valid := by
        intro i x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        obtain ⟨-, hl, hr⟩ := mem_filter.mp hy
        exact mem_Ioo.mpr ⟨by omega, by change (y - u i).toNat < (w i - u i).toNat; omega⟩
      length_eq := by
        intro i
        rw [eu, ew]
        change (((w i - u i).toNat : ℕ) : ℤ) = w i - u i
        exact Int.toNat_of_nonneg (sub_nonneg.mpr (hdiag i).le)
      lower_bound := by
        intro i j h
        rw [eu, ew]
        exact hlower i j h
      cuts_eq := by
        intro i
        dsimp only
        rw [eu, ew] }
  let Z' (i : Fin t) : ↥(edgeComponents (diagramInterior D)) :=
    ⟨translate v (Z i), hcomps.symm ▸ mem_image_of_mem _ (hZ i)⟩
  refine ⟨B, Equiv.ofBijective Z' ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j h
    exact hZinj (htransInj (congrArg Subtype.val h))
  · intro C
    have hc : C.val ∈ I.image (CornerGluing.translate v) := by
      change C.val ∈ (edgeComponents (diagramInterior P.cells)).image (CornerGluing.translate v)
      rw [← hcomps]
      exact C.property
    obtain ⟨C', hC', hC⟩ := mem_image.mp hc
    obtain ⟨i, hi⟩ := hZsurj C' hC'
    exact ⟨i, Subtype.ext ((congrArg (CornerGluing.translate v) hi).trans hC)⟩
  · intro i
    change OutsideDeterminant.stripSchur CornerGluing.hh T
      ((zetaSet P \ xiSet P).orderEmbOfFin hUc i.succ)
      ((xiSet P \ zetaSet P).orderEmbOfFin hWc i.castSucc) =
      SkewGluing.cellSchur (SkewGluing.translate v (Z i))
    rw [eu, ew, hus, hwc, SkewGluing.cellSchur_translate]
    exact component_strip_eq_schur hH (hZ i)
  · intro m ht0 hspan i
    have hwidth (j : Fin t) : r j - c j = m := by
      have e := hspan (Z' j).val (Z' j).property
      change span (CornerGluing.translate v (Z j)) = m at e
      rw [span_translate] at e
      have h := span_eq_of_isConnectedSkew
        (isConnectedSkew_component P.isSkew_cells.interior (hZ j))
      rw [e] at h
      dsimp only [r, c]
      omega
    change m < (w i - u i).toNat
    by_cases h0 : (i : ℕ) = 0
    · let j : Fin t := ⟨0, ht0⟩
      have hj : j.castSucc = i := Fin.ext h0.symm
      have hi : i = 0 := Fin.ext h0
      have hwi : w i = r j := hj ▸ hwc j
      rw [hwi, hi, hu0]
      have h := hwidth j
      have hp := hc j
      omega
    · let j : Fin t := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
      have hj : j.succ = i := Fin.ext (by simp [j]; omega)
      have huj : u i = c j := hj ▸ hus j
      have hwj : r j < w i := by
        rw [← hwc, ← hj]
        exact hw (Fin.castSucc_lt_succ (i := j))
      rw [huj]
      have h := hwidth j
      omega

/-- Ribbon interior components supply the geometrically correct outside board, with its
first lower band given by the actual component functions. -/
theorem exists_board_of_ribbon_components {D : Diagram} (hD : SkewGluing.IsConnectedSkew D)
    (hR : ∀ Z ∈ edgeComponents (diagramInterior D), SkewGluing.Plan.IsRibbon Z) :
    let t := (edgeComponents (diagramInterior D)).card
    ∃ (B : ProbeOutsideBoard D (t + 1)) (Z : Fin t ≃ ↥(edgeComponents (diagramInterior D))),
      (∀ i, B.entry i.succ i.castSucc = SkewGluing.cellSchur (Z i).val) ∧
      (∀ m : ℕ, 0 < t → (∀ C ∈ edgeComponents (diagramInterior D), span C = m) →
        ∀ i, m < (B.length i : ℕ)) := by
  obtain ⟨n, P, v, hp⟩ := (show IsConnectedSkew D from hD).exists_profile_cells
  exact exists_board_of_heightTwo P (heightTwo_of_ribbon_components P v hp hR) hD v hp

/-- Read the first lower band at any indices satisfying the successor relation. -/
theorem lower_entry_eq_of_succ {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1))
    (F : Fin t → SkewGluing.Lambda) (hF : ∀ k, B.entry k.succ k.castSucc = F k)
    (i j : Fin (t + 1)) (h : (j : ℕ) + 1 = i) :
    ∃ k : Fin t, B.entry i j = F k := by
  let k : Fin t := ⟨j, by have := i.isLt; omega⟩
  have hj : k.castSucc = j := Fin.ext rfl
  have hi : k.succ = i := Fin.ext h
  exact ⟨k, by rw [← hi, ← hj]; exact hF k⟩

/-- On the discrete-source side the actual lower entries are `h₁`, and every diagonal
response is strictly longer than one cell. -/
theorem exists_source_board_of_discrete {D : Diagram} (hD : SkewGluing.IsConnectedSkew D)
    (hd : HasDiscreteInterior D) (ht : 0 < (edgeComponents (diagramInterior D)).card) :
    let t := (edgeComponents (diagramInterior D)).card
    ∃ B : ProbeOutsideBoard D (t + 1),
      (∀ i j : Fin (t + 1), (j : ℕ) + 1 = i → B.entry i j = MvPolynomial.X 1) ∧
      ∀ i, 1 < (B.length i : ℕ) := by
  obtain ⟨n, P, v, hp⟩ := (show IsConnectedSkew D from hD).exists_profile_cells
  obtain ⟨B, Z, hb, hs⟩ := exists_board_of_heightTwo P
    (heightTwo_of_discrete (P := P) v hp hd) hD v hp
  refine ⟨B, ?_, hs 1 ht ?_⟩
  · intro i j h
    obtain ⟨k, hk⟩ := lower_entry_eq_of_succ B _ hb i j h
    obtain ⟨x, hx⟩ := card_eq_one.mp (hd (Z k).val (Z k).property)
    rw [hk, hx, SkewGluing.cellSchur_singleton]
  · intro C hC
    obtain ⟨x, hx⟩ := card_eq_one.mp (hd C hC)
    simp [hx, span, contents]

/-- On the uniform ribbon side every actual lower entry is the reference component function
and every diagonal response is longer than that component's span. -/
theorem exists_fine_board_of_uniform_ribbons {D V : Diagram}
    (hD : SkewGluing.IsConnectedSkew D) (hV : SkewGluing.Plan.IsRibbon V)
    (hR : ∀ Z ∈ edgeComponents (diagramInterior D),
      SkewGluing.Plan.IsRibbon Z ∧ SkewGluing.cellSchur Z = SkewGluing.cellSchur V)
    (ht : 0 < (edgeComponents (diagramInterior D)).card) :
    let t := (edgeComponents (diagramInterior D)).card
    ∃ B : ProbeOutsideBoard D (t + 1),
      (∀ i j : Fin (t + 1), (j : ℕ) + 1 = i → B.entry i j = SkewGluing.cellSchur V) ∧
      ∀ i, span V < (B.length i : ℕ) := by
  obtain ⟨B, Z, hb, hs⟩ :=
    exists_board_of_ribbon_components hD (fun C hC => (hR C hC).1)
  refine ⟨B, ?_, hs (span V) ht ?_⟩
  · intro i j h
    obtain ⟨k, hk⟩ := lower_entry_eq_of_succ B _ hb i j h
    exact hk.trans (hR (Z k).val (Z k).property).2
  · intro C hC
    exact SkewGluing.span_eq_of_cellSchur_eq (hR C hC).1.1 hV.1 (hR C hC).2

end ProbeOutsideGeometry
end SkewPeriodComparison
