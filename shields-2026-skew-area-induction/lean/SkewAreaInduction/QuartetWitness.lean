/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.RootTransport
import SkewAreaInduction.Soundness

/-!
# Rooted witnesses for the one-column resonance

The six-row diagrams are defined by their original beta lists. A case-(c) chart is
constructed on each diagram, including the boundary with two unit cofactor slots.
-/

namespace SkewAreaInduction

open SkewGluing
open scoped BigOperators

private def rowCells (i l u : ℤ) : Diagram := (Finset.Icc l u).image fun j => (i, j)

private theorem mem_rowCells {i l u r c : ℤ} :
    (r, c) ∈ rowCells i l u ↔ r = i ∧ l ≤ c ∧ c ≤ u := by
  simp only [rowCells, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hc⟩
    exact ⟨c, hc, rfl, rfl⟩

private theorem card_rowCells {i l u : ℤ} (h : l ≤ u + 1) :
    ((rowCells i l u).card : ℤ) = u + 1 - l := by
  rw [rowCells, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Int.card_Icc_of_le l u h]

private theorem disjoint_rowCells {i j l u l' u' : ℤ} (h : i ≠ j) :
    Disjoint (rowCells i l u) (rowCells j l' u') := by
  rw [Finset.disjoint_left]
  rintro ⟨r, c⟩ h₁ h₂
  exact h ((mem_rowCells.mp h₁).1.symm.trans (mem_rowCells.mp h₂).1)

private theorem rowCells_connected (i l u : ℤ) (h : l ≤ u) :
    IsConnectedSkew (rowCells i l u) := by
  refine isConnectedSkew_of_rows _ (l - i) (u - i) (fun _ => i) (fun _ => i)
    (by omega) (fun r k => ?_) (fun _ _ _ => le_rfl) (fun _ _ _ => Or.inl (sub_self i))
    (fun _ _ _ => Or.inl (sub_self i)) rfl rfl
  rw [mem_rowCells]
  omega

private theorem two_rows_connected {l₀ u₀ l₁ u₁ : ℤ} (h₁ : l₁ ≤ l₀)
    (h₂ : l₀ ≤ u₁) (h₃ : u₁ ≤ u₀) :
    IsConnectedSkew (rowCells 0 l₀ u₀ ∪ rowCells 1 l₁ u₁) := by
  refine isConnectedSkew_of_rows _ (l₁ - 1) u₀
    (fun k => if l₀ ≤ k then 0 else 1) (fun k => if k < u₁ then 1 else 0)
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k
    simp only [Finset.mem_union, mem_rowCells]
    split_ifs <;> omega
  · intro k hk hk'
    split_ifs <;> omega
  · intro k hk hk'
    split_ifs <;> omega
  · intro k hk hk'
    split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- The southwest row mark on the original two-row inner, with horizontal lower attachment
and vertical upper attachment. -/
def quartetMark (a b : ℤ) : MarkedInner where
  E := rowCells 0 b (2 * b - 1) ∪ rowCells 1 0 (b + a)
  W := rowCells 1 0 (b - 1)
  v := (-1, b)
  case := .c

private theorem quartet_upper (a b : ℤ) : (quartetMark a b).upper = rowCells 0 b (2 * b - 1) := by
  ext ⟨i, j⟩
  change (i, j) ∈ translate (-1, b) (rowCells 1 0 (b - 1)) ↔ _
  simp only [mem_translate, Prod.mk_sub_mk, mem_rowCells]
  omega

private theorem quartet_middle {a b : ℤ} (hb : 0 ≤ b) :
    (quartetMark a b).middle = rowCells 1 b (b + a) := by
  ext ⟨i, j⟩
  unfold MarkedInner.middle
  rw [quartet_upper]
  simp only [quartetMark, Finset.mem_sdiff, Finset.mem_union, mem_rowCells]
  omega

private theorem row_minContent {i l u : ℤ} (h : l ≤ u) :
    minContent (rowCells i l u) = l - i := by
  apply minContent_eq_of (content_mem_contents (mem_rowCells.mpr ⟨rfl, le_rfl, h⟩))
  intro k hk
  obtain ⟨⟨r, c⟩, hc, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hr, hl, _⟩ := mem_rowCells.mp hc
  change l - i ≤ c - r
  omega

private theorem row_maxContent {i l u : ℤ} (h : l ≤ u) :
    maxContent (rowCells i l u) = u - i := by
  apply maxContent_eq_of (content_mem_contents (mem_rowCells.mpr ⟨rfl, h, le_rfl⟩))
  intro k hk
  obtain ⟨⟨r, c⟩, hc, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hr, _, hu⟩ := mem_rowCells.mp hc
  change c - r ≤ u - i
  omega

private theorem quartet_E_minContent {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    minContent (quartetMark a b).E = -1 := by
  have hx : (1, 0) ∈ (quartetMark a b).E :=
    Finset.mem_union_right _ (mem_rowCells.mpr ⟨rfl, le_rfl, by omega⟩)
  apply minContent_eq_of (show -1 ∈ contents (quartetMark a b).E from content_mem_contents hx)
  intro k hk
  obtain ⟨⟨r, c⟩, hc, rfl⟩ := Finset.mem_image.mp hk
  simp only [quartetMark, Finset.mem_union, mem_rowCells] at hc
  change -1 ≤ c - r
  omega

private theorem quartet_E_maxContent {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    maxContent (quartetMark a b).E = 2 * b - 1 := by
  have hx : (0, 2 * b - 1) ∈ (quartetMark a b).E :=
    Finset.mem_union_left _ (mem_rowCells.mpr ⟨rfl, by omega, le_rfl⟩)
  apply maxContent_eq_of (show 2 * b - 1 ∈ contents (quartetMark a b).E by
    simpa [content] using content_mem_contents hx)
  intro k hk
  obtain ⟨⟨r, c⟩, hc, rfl⟩ := Finset.mem_image.mp hk
  simp only [quartetMark, Finset.mem_union, mem_rowCells] at hc
  change c - r ≤ 2 * b - 1
  omega

/-- All four marked hypotheses hold on the original inner, including `a = 0`. -/
theorem quartet_mark_legal {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    (quartetMark a b).IsLegal := by
  have hE : IsConnectedSkew (quartetMark a b).E :=
    two_rows_connected (by omega) (by omega) (by omega)
  have hW : IsConnectedSkew (quartetMark a b).W := rowCells_connected _ _ _ (by omega)
  have hmiddle := quartet_middle (a := a) (b := b) (by omega)
  have hnon : (quartetMark a b).IsNonemptyMark := by
    refine ⟨hW.2.1, hW, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨r, c⟩ hc
      simp only [quartetMark, Finset.mem_union, mem_rowCells] at hc ⊢
      omega
    · rw [quartet_upper]
      exact Finset.subset_union_left
    · have hm := sw_mem hE.2.1
      have hmin := content_sw hE.2.1
      rw [quartet_E_minContent ha hab] at hmin
      generalize sw (quartetMark a b).E = x at hm hmin ⊢
      rcases x with ⟨r, c⟩
      simp only [quartetMark, Finset.mem_union, mem_rowCells] at hm ⊢
      change c - r = -1 at hmin
      omega
    · have hm := ne_mem hE.2.1
      have hmax := content_ne hE.2.1
      rw [quartet_E_maxContent ha hab] at hmax
      generalize ne (quartetMark a b).E = x at hm hmax ⊢
      rcases x with ⟨r, c⟩
      rw [quartet_upper]
      simp only [quartetMark, Finset.mem_union, mem_rowCells] at hm ⊢
      change c - r = 2 * b - 1 at hmax
      omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        change AttachCase.c = AttachCase.a at h
        cases h
      · intro h
        change AttachCase.c = AttachCase.b at h
        cases h
      · intro _
        constructor
        · refine ⟨(1, b), ?_, ?_, ?_⟩
          · rw [hmiddle, mem_rowCells]; omega
          · simp [hmiddle, row_minContent (show b ≤ b + a by omega), content]
          · change (1, b - 1) ∈ rowCells 1 0 (b - 1)
            exact mem_rowCells.mpr ⟨rfl, by omega, le_rfl⟩
        · refine ⟨(1, b + a), ?_, ?_, ?_⟩
          · rw [hmiddle, mem_rowCells]; omega
          · simp [hmiddle, row_maxContent (show b ≤ b + a by omega), content]
          · rw [quartet_upper]
            change (0, b + a) ∈ rowCells 0 b (2 * b - 1)
            exact mem_rowCells.mpr ⟨rfl, by omega, by omega⟩
      · intro h
        change AttachCase.c = AttachCase.d at h
        cases h
  refine ⟨⟨hE, Or.inr hnon⟩, ?_, ?_, ?_, ?_⟩
  · intro T hT hlt _ hcontents
    exfalso
    apply (not_le_of_gt hlt)
    rintro ⟨r, c⟩ hc
    have h₁ := Finset.mem_powerset.mp hT hc
    have h₂ := content_mem_contents hc
    rw [hcontents] at h₂
    obtain ⟨⟨r', c'⟩, h₃, h₄⟩ := Finset.mem_image.mp h₂
    simp only [quartetMark, Finset.mem_union, mem_rowCells] at h₁ h₃ ⊢
    change c' - r' = c - r at h₄
    omega
  · have hspan := span_eq_of_isConnectedSkew hW
    change ((quartetMark a b).width : ℤ) =
      maxContent (rowCells 1 0 (b - 1)) - minContent (rowCells 1 0 (b - 1)) + 1 at hspan
    rw [row_maxContent (show 0 ≤ b - 1 by omega),
      row_minContent (show 0 ≤ b - 1 by omega)] at hspan
    change 0 ≤ ((quartetMark a b).width : ℤ) ∧ ((quartetMark a b).width : ℤ) < b + 1
    omega
  · constructor
    · have he : (quartetMark a b).E \ (quartetMark a b).W =
          rowCells 0 b (2 * b - 1) ∪ rowCells 1 b (b + a) := by
        ext ⟨r, c⟩
        simp only [quartetMark, Finset.mem_union, Finset.mem_sdiff, mem_rowCells]
        omega
      rw [he]
      exact two_rows_connected le_rfl (by omega) (by omega)
    · have he : (quartetMark a b).E \ (quartetMark a b).upper = rowCells 1 0 (b + a) := by
        ext ⟨r, c⟩
        rw [quartet_upper]
        simp only [quartetMark, Finset.mem_union, Finset.mem_sdiff, mem_rowCells]
        omega
      rw [he]
      exact rowCells_connected _ _ _ (by omega)
  · rintro k _ ⟨r, c⟩ hx _ _ _
    change (r, c) ∈ translate (k • (quartetMark a b).v) (quartetMark a b).middle ∧
      (r, c) + eCell ∈ translate (k • (quartetMark a b).v) (quartetMark a b).middle at hx
    obtain ⟨hx₁, hx₂⟩ := hx
    simp only [mem_translate, hmiddle] at hx₁ hx₂
    generalize k • (quartetMark a b).v = s at hx₁ hx₂
    rcases s with ⟨s, t⟩
    change (r - s, c - t) ∈ rowCells 1 b (b + a) at hx₁
    change (r + 1 - s, c + 1 - t) ∈ rowCells 1 b (b + a) at hx₂
    rw [mem_rowCells] at hx₁ hx₂
    omega

private theorem quartet_inner_card {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    (((quartetMark a b).E).card : ℤ) = 2 * b + a + 1 := by
  change ((rowCells 0 b (2 * b - 1) ∪ rowCells 1 0 (b + a)).card : ℤ) = _
  rw [Finset.card_union_of_disjoint (disjoint_rowCells (by decide)), Nat.cast_add,
    card_rowCells (by omega), card_rowCells (by omega)]
  omega

/-- The outer partition and its normalized rotation. `false` selects `(3,2,2)`, and `true`
selects `(3,3,3)/(1,1)`. -/
def quartetOuter (middle : Bool) : Diagram :=
  if middle then {(0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)}
  else {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1)}

private theorem quartet_outer_connected (m : Bool) : IsConnectedSkew (quartetOuter m) := by
  cases m <;> decide

private theorem quartet_outer_card (m : Bool) : (quartetOuter m).card = 7 := by
  cases m <;> rfl

private theorem quartet_outer_turn : quartetOuter true = translate (2, 2) (rotate (quartetOuter false)) := by
  decide

/-- The upper beta list of the original end (`false`) or middle (`true`) parent. -/
def quartetBetaX (m : Bool) (a b : ℤ) : Fin 6 → ℤ :=
  let d := b + 1
  if m then ![6 * d - 1, 5 * d + a, 5 * d - 1, 4 * d + a, 4 * d - 1, d + a]
  else ![6 * d - 1, 5 * d + a, 4 * d + a, 4 * d - 1, 3 * d + a, 3 * d - 1]

/-- The common lower beta list of the two original parents. -/
def quartetBetaY (b : ℤ) : Fin 6 → ℤ :=
  let d := b + 1
  ![5 * d, 4 * d, 3 * d, 2 * d, d, 0]

/-- The original diagram with the displayed beta lists, not defined by composition.
Columns are shifted by five from the usual beta-cell coordinates. -/
def quartetBoard (m : Bool) (a b : ℤ) : Diagram :=
  Finset.univ.biUnion fun i : Fin 6 =>
    rowCells (i.val : ℤ) (quartetBetaY b i + i.val - 5) (quartetBetaX m a b i + i.val - 6)

private theorem quartet_board_card {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) :
    ((quartetBoard m a b).card : ℤ) = 3 * a + 10 * b + 7 := by
  have hd : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun i : Fin 6 => rowCells (i.val : ℤ) (quartetBetaY b i + i.val - 5)
        (quartetBetaX m a b i + i.val - 6)) := by
    intro i _ j _ hij
    apply disjoint_rowCells
    intro h
    exact hij (Fin.ext (by exact_mod_cast h))
  have hlen (i : Fin 6) : quartetBetaY b i + i.val - 5 ≤ quartetBetaX m a b i + i.val - 6 + 1 := by
    cases m <;> fin_cases i <;> norm_num [quartetBetaY, quartetBetaX] <;> omega
  rw [quartetBoard, Finset.card_biUnion hd, Nat.cast_sum]
  simp_rw [card_rowCells (hlen _)]
  cases m <;> norm_num [Fin.sum_univ_succ, quartetBetaY, quartetBetaX] <;> omega

/-- The case-(c) chart with the appropriate outer on each original. -/
def quartetChart (m : Bool) (a b : ℤ) : Chart := ⟨quartetOuter m, quartetMark a b⟩

/-- Both factors are connected and nonsingleton, and the native mark is legal. -/
theorem quartet_chart_proper {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) :
    (quartetChart m a b).IsProperLegal := by
  refine ⟨quartet_outer_connected m, ?_, ?_, quartet_mark_legal ha hab⟩
  · change 2 ≤ (quartetOuter m).card
    rw [quartet_outer_card]; decide
  · change 2 ≤ (quartetMark a b).E.card
    have := quartet_inner_card ha hab
    omega

private def address (m : Bool) (x : ℤ × ℤ) : ℤ × ℤ :=
  (content x + 2, x.1 - diagLo (quartetOuter m) (content x))

private def sameRibbon (m : Bool) (x : ℤ × ℤ) : Prop :=
  (quartetMark 0 1).SameRibbon (quartetOuter m) x

private instance (m : Bool) (x : ℤ × ℤ) : Decidable (sameRibbon m x) := by
  unfold sameRibbon
  infer_instance

private def copySites : Bool → List (ℤ × ℤ)
  | false => [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (1, 1), (2, 1)]
  | true => [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (2, 1), (3, 1)]

private def supplementSites : Bool → List (ℤ × ℤ)
  | false => [(0, 0), (1, 0), (1, 1)]
  | true => [(1, 0), (2, 0), (2, 1)]

private theorem copy_sites (m : Bool) :
    (quartetOuter m).image (address m) = (copySites m).toFinset := by
  cases m <;> decide

private theorem supplement_sites (m : Bool) :
    ((quartetOuter m).filter (sameRibbon m)).image (address m) = (supplementSites m).toFinset := by
  cases m <;> decide

private def copyShift (b : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (4 - p.1 + p.2, p.1 * b + p.2)

private theorem origin_eq (m : Bool) (a b : ℤ) (x : ℤ × ℤ) :
    (2, 2 * b) + (quartetMark a b).origin (quartetOuter m) x = copyShift b (address m x) := by
  rcases x with ⟨i, j⟩
  apply Prod.ext
  · change 2 + ((j - i) * (-1) + (i - diagLo (quartetOuter m) (j - i)) * 1) =
      4 - (j - i + 2) + (i - diagLo (quartetOuter m) (j - i))
    ring
  · change 2 * b + ((j - i) * b + (i - diagLo (quartetOuter m) (j - i)) * 1) =
      (j - i + 2) * b + (i - diagLo (quartetOuter m) (j - i))
    ring

private theorem mem_shifted_parent (m : Bool) (a b : ℤ) (x : ℤ × ℤ) :
    x ∈ translate (2, 2 * b) (quartetChart m a b).parent ↔
      (∃ p ∈ (copySites m).toFinset, x ∈ translate (copyShift b p) (quartetMark a b).E) ∨
      (∃ p ∈ (supplementSites m).toFinset,
        x ∈ translate (copyShift b p + eCell) (quartetMark a b).upper) := by
  change x ∈ translate (2, 2 * b) ((quartetMark a b).compose (quartetOuter m)) ↔ _
  rw [mem_translate, MarkedInner.mem_compose (quartet_outer_connected m).2.1,
    ← copy_sites, ← supplement_sites]
  simp only [Finset.mem_image, Finset.mem_filter]
  have hc (y : ℤ × ℤ) :
      x - (2, 2 * b) ∈ translate ((quartetMark a b).origin (quartetOuter m) y) (quartetMark a b).E ↔
        x ∈ translate (copyShift b (address m y)) (quartetMark a b).E := by
    rw [← mem_translate (v := (2, 2 * b)), translate_translate, origin_eq]
  have hs (y : ℤ × ℤ) :
      x - (2, 2 * b) ∈ translate
        ((quartetMark a b).origin (quartetOuter m) y + (quartetMark a b).supplementalShift)
        (quartetMark a b).upper ↔
        x ∈ translate (copyShift b (address m y) + eCell) (quartetMark a b).upper := by
    rw [← mem_translate (v := (2, 2 * b)), translate_translate, ← add_assoc, origin_eq]
    rfl
  simp only [hc, hs]
  constructor
  · rintro (⟨y, hy, h⟩ | ⟨y, hy, hr, h⟩)
    · exact Or.inl ⟨_, ⟨y, hy, rfl⟩, h⟩
    · exact Or.inr ⟨_, ⟨y, ⟨hy, hr⟩, rfl⟩, h⟩
  · rintro (⟨_, ⟨y, hy, rfl⟩, h⟩ | ⟨_, ⟨y, ⟨hy, hr⟩, rfl⟩, h⟩)
    · exact Or.inl ⟨y, hy, h⟩
    · exact Or.inr ⟨y, hy, hr, h⟩

private def copyRow (a b r c : ℤ) (p : ℤ × ℤ) : Prop :=
  (r = 4 - p.1 + p.2 ∧ b ≤ c - (p.1 * b + p.2) ∧ c - (p.1 * b + p.2) ≤ 2 * b - 1) ∨
    (r = 5 - p.1 + p.2 ∧ 0 ≤ c - (p.1 * b + p.2) ∧ c - (p.1 * b + p.2) ≤ b + a)

private theorem mem_copy (a b r c : ℤ) (p : ℤ × ℤ) :
    (r, c) ∈ translate (copyShift b p) (quartetMark a b).E ↔ copyRow a b r c p := by
  simp only [copyRow, copyShift, mem_translate, Prod.mk_sub_mk, quartetMark, Finset.mem_union,
    mem_rowCells]
  omega

private def supplementRow (b r c : ℤ) (p : ℤ × ℤ) : Prop :=
  r = 5 - p.1 + p.2 ∧ b ≤ c - (p.1 * b + p.2 + 1) ∧
    c - (p.1 * b + p.2 + 1) ≤ 2 * b - 1

private theorem mem_supplement (a b r c : ℤ) (p : ℤ × ℤ) :
    (r, c) ∈ translate (copyShift b p + eCell) (quartetMark a b).upper ↔
      supplementRow b r c p := by
  simp only [supplementRow, quartet_upper, copyShift, eCell, mem_translate, Prod.mk_add_mk,
    Prod.mk_sub_mk, mem_rowCells]
  omega

private def betaRow (m : Bool) (a b r c : ℤ) (i : Fin 6) : Prop :=
  r = i.val ∧ quartetBetaY b i + i.val - 5 ≤ c ∧ c ≤ quartetBetaX m a b i + i.val - 6

private theorem mem_quartet_board (m : Bool) (a b r c : ℤ) :
    (r, c) ∈ quartetBoard m a b ↔ ∃ i, betaRow m a b r c i := by
  simp only [quartetBoard, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_rowCells, betaRow]

private def atSite {α : Type*} (P : α → Prop) : List α → Prop
  | [] => False
  | p :: ps => P p ∨ atSite P ps

private theorem exists_mem_sites {α : Type*} [DecidableEq α] (P : α → Prop) (ps : List α) :
    (∃ p ∈ ps.toFinset, P p) ↔ atSite P ps := by
  induction ps with
  | nil => simp [atSite]
  | cons p ps ih =>
    simp only [List.toFinset_cons, Finset.exists_mem_insert, atSite, ih]

private def originalRows (m : Bool) (a b r c : ℤ) : Prop := ∃ i, betaRow m a b r c i

private def placedRows (m : Bool) (a b r c : ℤ) : Prop :=
  atSite (copyRow a b r c) (copySites m) ∨ atSite (supplementRow b r c) (supplementSites m)

private theorem original_rows_at (m : Bool) (a b c : ℤ) (i : Fin 6) :
    originalRows m a b i.val c ↔ betaRow m a b i.val c i := by
  constructor
  · rintro ⟨j, h⟩
    have hji : i = j := Fin.ext (by exact_mod_cast h.1)
    subst j
    exact h
  · exact fun h => ⟨i, h⟩

private theorem placed_rows_at_zero {a b : ℤ} (m : Bool) (c : ℤ) :
    betaRow m a b 0 c 0 ↔ placedRows m a b 0 c := by
  cases m <;>
    norm_num [placedRows, copySites, supplementSites, atSite, betaRow, quartetBetaX, quartetBetaY,
      copyRow, supplementRow] <;> omega

private theorem placed_rows_at_one {a b : ℤ} (ha : 0 ≤ a) (m : Bool) (c : ℤ) :
    betaRow m a b 1 c 1 ↔ placedRows m a b 1 c := by
  cases m <;>
    norm_num [placedRows, copySites, supplementSites, atSite, betaRow, quartetBetaX, quartetBetaY,
      copyRow, supplementRow] <;> omega

private theorem placed_rows_at_two {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) (c : ℤ) :
    betaRow m a b 2 c 2 ↔ placedRows m a b 2 c := by
  cases m <;>
    norm_num [placedRows, copySites, supplementSites, atSite, betaRow, quartetBetaX, quartetBetaY,
      copyRow, supplementRow] <;> omega

private theorem placed_rows_at_three {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) (c : ℤ) :
    betaRow m a b 3 c 3 ↔ placedRows m a b 3 c := by
  cases m <;>
    norm_num [placedRows, copySites, supplementSites, atSite, betaRow, quartetBetaX, quartetBetaY,
      copyRow, supplementRow] <;> omega

private theorem placed_rows_at_four {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) (c : ℤ) :
    betaRow m a b 4 c 4 ↔ placedRows m a b 4 c := by
  cases m <;>
    norm_num [placedRows, copySites, supplementSites, atSite, betaRow, quartetBetaX, quartetBetaY,
      copyRow, supplementRow] <;> omega

private theorem placed_rows_at_five {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) (c : ℤ) :
    betaRow m a b 5 c 5 ↔ placedRows m a b 5 c := by
  cases m <;>
    norm_num [placedRows, copySites, supplementSites, atSite, betaRow, quartetBetaX, quartetBetaY,
      copyRow, supplementRow] <;> omega

private theorem no_placed_rows_outside (m : Bool) (a b r c : ℤ) (hr : r < 0 ∨ 5 < r) :
    ¬ placedRows m a b r c := by
  cases m <;>
    norm_num [placedRows, copySites, supplementSites, atSite, copyRow, supplementRow] <;> omega

private theorem beta_rows_eq_copy_rows {a b : ℤ} (ha : 0 ≤ a) (hab : a < b)
    (m : Bool) (r c : ℤ) :
    (∃ i, betaRow m a b r c i) ↔ (∃ p ∈ (copySites m).toFinset, copyRow a b r c p) ∨
      ∃ p ∈ (supplementSites m).toFinset, supplementRow b r c p := by
  rw [exists_mem_sites, exists_mem_sites]
  change originalRows m a b r c ↔ placedRows m a b r c
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ (r < 0 ∨ 5 < r) by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | hr
  · exact (original_rows_at m a b c 0).trans (placed_rows_at_zero m c)
  · exact (original_rows_at m a b c 1).trans (placed_rows_at_one ha m c)
  · exact (original_rows_at m a b c 2).trans (placed_rows_at_two ha hab m c)
  · exact (original_rows_at m a b c 3).trans (placed_rows_at_three ha hab m c)
  · exact (original_rows_at m a b c 4).trans (placed_rows_at_four ha hab m c)
  · exact (original_rows_at m a b c 5).trans (placed_rows_at_five ha hab m c)
  · refine iff_of_false ?_ (no_placed_rows_outside m a b r c hr)
    rintro ⟨i, hi⟩
    have he : r = (i.val : ℤ) := hi.1
    have hlt := i.isLt
    omega

/-- The native composition is the original six-row beta board, cell for cell.
The comparison includes every same-ribbon supplement, including those already covered by copies. -/
theorem quartet_chart_of {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) :
    (quartetChart m a b).IsChartOf (quartetBoard m a b) := by
  refine ⟨(2, 2 * b), ?_⟩
  apply Finset.ext
  rintro ⟨r, c⟩
  rw [mem_quartet_board m a b r c, mem_shifted_parent m a b (r, c)]
  simp_rw [mem_copy a b r c, mem_supplement a b r c]
  exact beta_rows_eq_copy_rows ha hab m r c

/-- The named board is an actual connected skew diagram. -/
theorem quartet_board_connected {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) :
    IsConnectedSkew (quartetBoard m a b) := by
  obtain ⟨t, ht⟩ := quartet_chart_of ha hab m
  rw [ht]
  exact isConnectedSkew_translate t
    ((quartet_mark_legal ha hab).isConnectedSkew_compose (quartet_outer_connected m))

/-- The chart factors have the stated areas and are both strictly smaller than the original. -/
theorem quartet_chart_areas {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) :
    (quartetChart m a b).D.card = 7 ∧
      ((quartetChart m a b).ω.E.card : ℤ) = 2 * b + a + 1 ∧
      ((quartetBoard m a b).card : ℤ) = 3 * a + 10 * b + 7 ∧
      1 < (quartetChart m a b).D.card ∧ (quartetChart m a b).D.card < (quartetBoard m a b).card ∧
      1 < (quartetChart m a b).ω.E.card ∧ (quartetChart m a b).ω.E.card < (quartetBoard m a b).card := by
  have hD : (quartetChart m a b).D.card = 7 := quartet_outer_card m
  have hE : ((quartetChart m a b).ω.E.card : ℤ) = 2 * b + a + 1 := quartet_inner_card ha hab
  have hP := quartet_board_card ha hab m
  exact ⟨hD, hE, hP, by omega, by omega, by omega, by omega⟩

/-- The actual whole equality follows from soundness on the two identified charts:
the marked inner is the same and the two outers are half-turns of one another. -/
theorem quartet_whole_eq {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    cellSchur (quartetBoard false a b) = cellSchur (quartetBoard true a b) := by
  have houter : cellSchur (quartetOuter false) = cellSchur (quartetOuter true) := by
    rw [quartet_outer_turn, cellSchur_translate, cellSchur_rotate]
  have hcompose : cellSchur ((quartetMark a b).compose (quartetOuter false)) =
      cellSchur ((quartetMark a b).compose (quartetOuter true)) :=
    cellSchur_compose_of_cellSchur_eq (quartet_mark_legal ha hab)
      (quartet_outer_connected false) (quartet_outer_connected true) houter
  rw [← cellSchur_parent_eq (χ := quartetChart false a b) (quartet_chart_of ha hab false),
    ← cellSchur_parent_eq (χ := quartetChart true a b) (quartet_chart_of ha hab true)]
  exact hcompose

/-- Whole turn transports the actual chart, with both of its marks and all supplemental cells. -/
theorem quartet_rotated_chart_of {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : Bool) :
    (quartetChart m a b).rotate.IsProperLegal ∧
      (quartetChart m a b).rotate.IsChartOf (rotate (quartetBoard m a b)) := by
  have hp := quartet_chart_proper ha hab m
  obtain ⟨t, ht⟩ := quartet_chart_of ha hab m
  refine ⟨hp.rotate, -t, ?_⟩
  rw [ht, rotate_translate_eq, Chart.parent_rotate hp]

/-- A diagram with the whole Schur function of the end board admits an original-area rooted
witness, namely the explicitly charted middle board. -/
theorem quartet_exists_rooted_witness {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) {F : Diagram}
    (hF : cellSchur (quartetBoard false a b) = cellSchur F) :
    ∃ X : Diagram, IsConnectedSkew X ∧ cellSchur X = cellSchur F ∧ HasProperChart X :=
  exists_rooted_witness_of_chart (quartet_board_connected ha hab true)
    ((quartet_whole_eq ha hab).symm.trans hF) (quartet_chart_proper ha hab true)
    (quartet_chart_of ha hab true)

end SkewAreaInduction
