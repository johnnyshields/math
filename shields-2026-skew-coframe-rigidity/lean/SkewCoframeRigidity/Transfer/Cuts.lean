/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Coframe.Algebra

/-!
# Height-one cuts and the three flag intervals

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`).

The proper rows and columns of a normalized diagram are split by their absolute flag values into
the intervals `[0,l]`, `(l,u]`, `(u,M]`.  This module proves what the proof of
`sc:middle-transfer` asserts about the split: a height-one cut makes the proper row and column
counts equal, so the diagonal blocks are square (the row block code and the column block code of
every index agree), and flags that agree through `l` and strictly after `u` place the same proper
indices in the left and right blocks with the same flag values.  Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open SkewCofactorIndependence SkewCoframeRigidity.Coframe

/-- The set `X` of row flags of a diagram. -/
def rowFlags {m : ℕ} (D : BetaDiagram m) : Finset ℤ := Finset.univ.image D.row

/-- The set `Y` of column flags of a diagram. -/
def colFlags {m : ℕ} (D : BetaDiagram m) : Finset ℤ := Finset.univ.image D.col

/-- The boundary height at `k`: `#{y ∈ Y : y ≤ k} - #{x ∈ X : x ≤ k}`. -/
def boundaryHeight {m : ℕ} (D : BetaDiagram m) (k : ℤ) : ℤ :=
  (((colFlags D).filter (· ≤ k)).card : ℤ) - ((rowFlags D).filter (· ≤ k)).card

/-- The row and column flags of `A` and `B` agree through `l` and strictly after `u`. -/
structure FlagsAgree {m : ℕ} (l u : ℤ) (A B : BetaDiagram m) : Prop where
  row_le : (rowFlags A).filter (· ≤ l) = (rowFlags B).filter (· ≤ l)
  col_le : (colFlags A).filter (· ≤ l) = (colFlags B).filter (· ≤ l)
  row_gt : (rowFlags A).filter (u < ·) = (rowFlags B).filter (u < ·)
  col_gt : (colFlags A).filter (u < ·) = (colFlags B).filter (u < ·)

/-- The block code of a position for the cuts `l ≤ u`: `0` on `[0,l]`, `1` on `(l,u]`, `2` after
`u`. -/
def cutBlock (l u x : ℤ) : Fin 3 := if x ≤ l then 0 else if x ≤ u then 1 else 2

theorem cutBlock_mono (l u : ℤ) {x y : ℤ} (h : x ≤ y) : cutBlock l u x ≤ cutBlock l u y := by
  unfold cutBlock
  split_ifs <;> first | omega

theorem lt_of_cutBlock_lt (l u : ℤ) {x y : ℤ} (h : cutBlock l u x < cutBlock l u y) : x < y := by
  by_contra hxy
  exact absurd (cutBlock_mono l u (not_lt.mp hxy)) (not_le.mpr h)

variable {n : ℕ}

/-- The block code of the proper row `i` (the row `X_{i+2}` in decreasing order). -/
def rowBlock (l u : ℤ) (D : BetaDiagram (n + 1)) (i : Fin n) : Fin 3 := cutBlock l u (D.row i.succ)

/-- The block code of the proper column `j`. -/
def colBlock (l u : ℤ) (D : BetaDiagram (n + 1)) (j : Fin n) : Fin 3 :=
  cutBlock l u (D.col j.castSucc)

section Counting

variable {m : ℕ} {f g : Fin m → ℤ}

theorem card_filter_le (hf : StrictAnti f) (i : Fin m) :
    (Finset.univ.filter fun k => f k ≤ f i).card = m - i.val := by
  have : (Finset.univ.filter fun k => f k ≤ f i) = Finset.Ici i := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    exact hf.le_iff_ge
  rw [this, Fin.card_Ici]

theorem card_filter_gt (hf : StrictAnti f) (i : Fin m) :
    (Finset.univ.filter fun k => f i < f k).card = i.val := by
  have : (Finset.univ.filter fun k => f i < f k) = Finset.Iio i := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact hf.lt_iff_gt
  rw [this, Fin.card_Iio]

theorem card_flags_filter (hf : StrictAnti f) (p : ℤ → Prop) [DecidablePred p] :
    ((Finset.univ.image f).filter p).card = (Finset.univ.filter fun k => p (f k)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]

/-- Flags agreeing through `l` have the same values at every index they occupy. -/
theorem agree_le (hf : StrictAnti f) (hg : StrictAnti g) {l : ℤ}
    (h : (Finset.univ.image f).filter (· ≤ l) = (Finset.univ.image g).filter (· ≤ l))
    (i : Fin m) (hi : f i ≤ l) : f i = g i := by
  have hx : f i ∈ (Finset.univ.image g).filter (· ≤ l) := by
    rw [← h]; simp [hi]
  obtain ⟨hxg, -⟩ := Finset.mem_filter.mp hx
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxg
  have hcnt : ((Finset.univ.image f).filter (· ≤ f i)).card =
      ((Finset.univ.image g).filter (· ≤ f i)).card := by
    have e : ∀ s : Finset ℤ, (s.filter (· ≤ f i)) = (s.filter (· ≤ l)).filter (· ≤ f i) := by
      intro s; ext y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hs, hy⟩; exact ⟨⟨hs, le_trans hy hi⟩, hy⟩
      · rintro ⟨⟨hs, _⟩, hy⟩; exact ⟨hs, hy⟩
    rw [e (Finset.univ.image f), e (Finset.univ.image g), h]
  have hg' : (Finset.univ.filter fun k => g k ≤ f i).card = m - j.val := by
    rw [← hj]; exact card_filter_le hg j
  rw [card_flags_filter hf, card_flags_filter hg, card_filter_le hf, hg'] at hcnt
  have := j.2; have := i.2
  have hij : j = i := Fin.ext (by omega)
  rw [← hj, hij]

/-- Flags agreeing strictly after `u` have the same values at every index they occupy. -/
theorem agree_gt (hf : StrictAnti f) (hg : StrictAnti g) {u : ℤ}
    (h : (Finset.univ.image f).filter (u < ·) = (Finset.univ.image g).filter (u < ·))
    (i : Fin m) (hi : u < f i) : f i = g i := by
  have hx : f i ∈ (Finset.univ.image g).filter (u < ·) := by
    rw [← h]; simp [hi]
  obtain ⟨hxg, -⟩ := Finset.mem_filter.mp hx
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxg
  have hcnt : ((Finset.univ.image f).filter (f i < ·)).card =
      ((Finset.univ.image g).filter (f i < ·)).card := by
    have e : ∀ s : Finset ℤ, (s.filter (f i < ·)) = (s.filter (u < ·)).filter (f i < ·) := by
      intro s; ext y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hs, hy⟩; exact ⟨⟨hs, lt_trans hi hy⟩, hy⟩
      · rintro ⟨⟨hs, _⟩, hy⟩; exact ⟨hs, hy⟩
    rw [e (Finset.univ.image f), e (Finset.univ.image g), h]
  have hg' : (Finset.univ.filter fun k => f i < g k).card = j.val := by
    rw [← hj]; exact card_filter_gt hg j
  rw [card_flags_filter hf, card_flags_filter hg, card_filter_gt hf, hg'] at hcnt
  have hij : i = j := Fin.ext hcnt
  rw [← hj, ← hij]

/-- Final segments of `Fin m` of equal size coincide. -/
theorem upperSet_eq_of_card_eq {S T : Finset (Fin m)} (hS : ∀ i j, i ≤ j → i ∈ S → j ∈ S)
    (hT : ∀ i j, i ≤ j → i ∈ T → j ∈ T) (h : S.card = T.card) : S = T := by
  by_cases hsub : S ⊆ T
  · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq h.symm)
  · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hsub
    have hTS : T ⊆ S := fun j hj => by
      rcases le_or_gt j i with hji | hij
      · exact absurd (hT j i hji hj) hiT
      · exact hS i j hij.le hiS
    exact (Finset.eq_of_subset_of_card_le hTS (le_of_eq h)).symm

theorem filter_le_iff_of_card_eq (hf : StrictAnti f) (hg : StrictAnti g) {k : ℤ}
    (h : (Finset.univ.filter fun i => f i ≤ k).card = (Finset.univ.filter fun i => g i ≤ k).card)
    (i : Fin m) : f i ≤ k ↔ g i ≤ k := by
  have := upperSet_eq_of_card_eq (S := Finset.univ.filter fun i => f i ≤ k)
    (T := Finset.univ.filter fun i => g i ≤ k)
    (fun a b hab ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact le_trans (hf.antitone hab) ha)
    (fun a b hab ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact le_trans (hg.antitone hab) ha) h
  have h2 := congrArg (i ∈ ·) this
  simpa using h2

end Counting


section Diagrams

variable {l u : ℤ}

theorem cutBlock_eq_of_agree {m : ℕ} {f g : Fin m → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (hle : (Finset.univ.image f).filter (· ≤ l) = (Finset.univ.image g).filter (· ≤ l))
    (hgt : (Finset.univ.image f).filter (u < ·) = (Finset.univ.image g).filter (u < ·))
    (i : Fin m) : cutBlock l u (f i) = cutBlock l u (g i) := by
  have hle' := agree_le hf hg hle i
  have hle'' := agree_le hg hf hle.symm i
  have hgt' := agree_gt hf hg hgt i
  have hgt'' := agree_gt hg hf hgt.symm i
  unfold cutBlock
  by_cases h1 : f i ≤ l
  · have := hle' h1; simp [h1, ← this]
  · by_cases h2 : g i ≤ l
    · exact absurd (hle'' h2 ▸ h2) h1
    · by_cases h3 : f i ≤ u
      · have h4 : ¬ u < g i := fun h => h1 (by have := hgt'' h; omega)
        simp [h1, h2, h3, show g i ≤ u by omega]
      · have := hgt' (by omega)
        simp [h1, h3, ← this]

theorem rowBlock_eq {A B : BetaDiagram (n + 1)} (h : FlagsAgree l u A B) :
    rowBlock l u A = rowBlock l u B := by
  funext i
  exact cutBlock_eq_of_agree A.row_strictAnti B.row_strictAnti h.row_le h.row_gt i.succ

theorem colBlock_eq {A B : BetaDiagram (n + 1)} (h : FlagsAgree l u A B) :
    colBlock l u A = colBlock l u B := by
  funext i
  exact cutBlock_eq_of_agree A.col_strictAnti B.col_strictAnti h.col_le h.col_gt i.castSucc

theorem row_eq_of_flagsAgree_le {A B : BetaDiagram (n + 1)} (h : FlagsAgree l u A B)
    (i : Fin (n + 1)) (hi : A.row i ≤ l) : A.row i = B.row i :=
  agree_le A.row_strictAnti B.row_strictAnti h.row_le i hi

theorem row_eq_of_flagsAgree_gt {A B : BetaDiagram (n + 1)} (h : FlagsAgree l u A B)
    (i : Fin (n + 1)) (hi : u < A.row i) : A.row i = B.row i :=
  agree_gt A.row_strictAnti B.row_strictAnti h.row_gt i hi

theorem col_eq_of_flagsAgree_le {A B : BetaDiagram (n + 1)} (h : FlagsAgree l u A B)
    (i : Fin (n + 1)) (hi : A.col i ≤ l) : A.col i = B.col i :=
  agree_le A.col_strictAnti B.col_strictAnti h.col_le i hi

theorem col_eq_of_flagsAgree_gt {A B : BetaDiagram (n + 1)} (h : FlagsAgree l u A B)
    (i : Fin (n + 1)) (hi : u < A.col i) : A.col i = B.col i :=
  agree_gt A.col_strictAnti B.col_strictAnti h.col_gt i hi

theorem card_rowFlags {m : ℕ} (D : BetaDiagram m) : (rowFlags D).card = m := by
  unfold rowFlags; rw [Finset.card_image_of_injective _ D.row_strictAnti.injective]; simp

theorem card_colFlags {m : ℕ} (D : BetaDiagram m) : (colFlags D).card = m := by
  unfold colFlags; rw [Finset.card_image_of_injective _ D.col_strictAnti.injective]; simp

/-- The boundary height at `k` is also `#{x ∈ X : x > k} - #{y ∈ Y : y > k}`. -/
theorem boundaryHeight_eq_card_gt {m : ℕ} (D : BetaDiagram m) (k : ℤ) :
    boundaryHeight D k = (((rowFlags D).filter (k < ·)).card : ℤ) -
      ((colFlags D).filter (k < ·)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := rowFlags D) (fun x : ℤ => x ≤ k)
  have h2 := Finset.card_filter_add_card_filter_not (s := colFlags D) (fun x : ℤ => x ≤ k)
  have e1 : (rowFlags D).filter (fun x : ℤ => ¬ x ≤ k) = (rowFlags D).filter (k < ·) := by
    apply Finset.filter_congr; intro x _; exact not_le
  have e2 : (colFlags D).filter (fun x : ℤ => ¬ x ≤ k) = (colFlags D).filter (k < ·) := by
    apply Finset.filter_congr; intro x _; exact not_le
  rw [e1, card_rowFlags] at h1
  rw [e2, card_colFlags] at h2
  unfold boundaryHeight
  omega

/-- Flags agreeing through `l` and strictly after `u` give equal heights at `l` and at `u`, for
diagrams with the same row count. -/
theorem FlagsAgree.boundaryHeight_eq_at_left {m : ℕ} {l u : ℤ} {A B : BetaDiagram m}
    (h : FlagsAgree l u A B) : boundaryHeight A l = boundaryHeight B l := by
  unfold boundaryHeight; rw [h.row_le, h.col_le]

theorem FlagsAgree.boundaryHeight_eq_at_right {m : ℕ} {l u : ℤ} {A B : BetaDiagram m}
    (h : FlagsAgree l u A B) : boundaryHeight A u = boundaryHeight B u := by
  rw [boundaryHeight_eq_card_gt, boundaryHeight_eq_card_gt, h.row_gt, h.col_gt]

variable {D : BetaDiagram (n + 1)}

theorem col_last_eq_zero (hD : D.Normalized) : D.col (Fin.last n) = 0 := by
  have := hD (Nat.succ_pos n)
  have e : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rwa [e] at this

theorem row_zero_eq_span (hD : D.Normalized) : D.row 0 = (span D : ℤ) := by
  rw [span_cast D, BetaDiagram.largestLabel, col_last_eq_zero hD, sub_zero]

/-- The proper counts at a height-one cut agree: the proper rows `≤ k` and the proper columns
`≤ k` are equally many, for `0 ≤ k < M`. -/
theorem properCount_eq (hD : D.Normalized) {k : ℤ} (hk0 : 0 ≤ k) (hkM : k < (span D : ℤ))
    (hh : boundaryHeight D k = 1) :
    (Finset.univ.filter fun i : Fin n => D.row i.succ ≤ k).card =
      (Finset.univ.filter fun j : Fin n => D.col j.castSucc ≤ k).card := by
  unfold boundaryHeight rowFlags colFlags at hh
  rw [card_flags_filter D.row_strictAnti, card_flags_filter D.col_strictAnti] at hh
  have hr : (Finset.univ.filter fun i : Fin (n + 1) => D.row i ≤ k).card =
      (Finset.univ.filter fun i : Fin n => D.row i.succ ≤ k).card := by
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    have : ¬ D.row 0 ≤ k := by rw [row_zero_eq_span hD]; omega
    simp [this]
  have hc : (Finset.univ.filter fun j : Fin (n + 1) => D.col j ≤ k).card =
      (Finset.univ.filter fun j : Fin n => D.col j.castSucc ≤ k).card + 1 := by
    simp only [Finset.card_filter, Fin.sum_univ_castSucc]
    simp [col_last_eq_zero hD, hk0]
  rw [hr, hc] at hh
  omega

/-- A height-one cut makes the proper row and column indices of each side agree. -/
theorem row_le_iff_col_le (hD : D.Normalized) {k : ℤ} (hk0 : 0 ≤ k) (hkM : k < (span D : ℤ))
    (hh : boundaryHeight D k = 1) (i : Fin n) : D.row i.succ ≤ k ↔ D.col i.castSucc ≤ k :=
  filter_le_iff_of_card_eq (f := fun i : Fin n => D.row i.succ)
    (g := fun j : Fin n => D.col j.castSucc)
    (D.row_strictAnti.comp_strictMono Fin.strictMono_succ)
    (D.col_strictAnti.comp_strictMono Fin.strictMono_castSucc) (properCount_eq hD hk0 hkM hh) i

/-- The diagonal blocks are square: the row and column block codes of every proper index
agree, when the diagram has height one at `l` and `u`, `0 ≤ l ≤ u < M`. -/
theorem rowBlock_eq_colBlock (hD : D.Normalized) (hl0 : 0 ≤ l) (hlu : l ≤ u)
    (huM : u < (span D : ℤ)) (hl : boundaryHeight D l = 1) (hu : boundaryHeight D u = 1) :
    rowBlock l u D = colBlock l u D := by
  funext i
  have h1 := row_le_iff_col_le hD hl0 (by omega) hl i
  have h2 := row_le_iff_col_le hD (by omega) huM hu i
  unfold rowBlock colBlock cutBlock
  by_cases a : D.row i.succ ≤ l
  · simp [a, h1.mp a]
  · have a' : ¬ D.col i.castSucc ≤ l := fun h => a (h1.mpr h)
    by_cases b : D.row i.succ ≤ u
    · simp [a, a', b, h2.mp b]
    · have b' : ¬ D.col i.castSucc ≤ u := fun h => b (h2.mpr h)
      simp [a, a', b, b']

end Diagrams

end SkewCoframeRigidity.Transfer
