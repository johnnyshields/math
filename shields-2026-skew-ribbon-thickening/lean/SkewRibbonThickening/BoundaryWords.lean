/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryBoard
import SkewRibbonThickening.RibbonPlacement
import SkewRibbonThickening.ThickenedWords

/-!
# Literal words on the physical boundary board

Identifies the grouped cut data of `eq:parent-lists` with the actual word
composition in `eq:cuts` of `shields-2026-skew-ribbon-thickening.tex`.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings BoundaryBoard

private theorem pSum_of_cuts {q : ℕ} (c : Fin (q + 2) → ℤ) (hc : StrictMono c)
    (h₀ : c 0 = 0) (j : ℕ) (hj : j < q + 2) :
    ((pSum (rowWord (ribbonFromCuts c hc).rotate) j : ℕ) : ℤ) = c ⟨j,hj⟩ := by
  induction j with
  | zero =>
    rw [pSum_zero, Nat.cast_zero, show (⟨0, hj⟩ : Fin (q + 2)) = 0 from Fin.ext rfl]
    exact h₀.symm
  | succ j ih =>
    let i : Fin (q + 1) := ⟨j, by omega⟩
    have hlen : (rowWord (ribbonFromCuts c hc).rotate).length = q + 1 := List.length_ofFn
    have hstep : pSum (rowWord (ribbonFromCuts c hc).rotate) (j + 1) =
        pSum (rowWord (ribbonFromCuts c hc).rotate) j + (ribbonFromCuts c hc).rotate.r i := by
      unfold pSum
      rw [List.take_succ_eq_append_getElem (by omega), List.sum_append]
      simp only [List.sum_singleton, rowWord, List.getElem_ofFn]
      rfl
    have hR : (ribbonFromCuts c hc).rotate.r i = (c i.succ - c i.castSucc).toNat := by
      simp only [Profile.rotate, ribbonFromCuts, ribbonProfile, Fin.rev_rev]
    have hpos := hc (Fin.castSucc_lt_succ (i := i))
    rw [hstep, Nat.cast_add, ih (by omega), hR, Int.toNat_of_nonneg (sub_nonneg.mpr hpos.le)]
    change c i.castSucc + (c i.succ - c i.castSucc) = c i.succ
    ring

/-- The bottom-to-top word of an increasing cut diagram has exactly the prescribed weight. -/
theorem sum_rowWord_rotate_of_cuts {q : ℕ} (c : Fin (q + 2) → ℤ) (hc : StrictMono c)
    (h₀ : c 0 = 0) : ((rowWord (ribbonFromCuts c hc).rotate).sum : ℤ) = c (Fin.last (q + 1)) := by
  have h := pSum_of_cuts c hc h₀ (q + 1) (by omega)
  have hlen : (rowWord (ribbonFromCuts c hc).rotate).length = q + 1 := List.length_ofFn
  have hp : pSum (rowWord (ribbonFromCuts c hc).rotate) (q + 1) =
      (rowWord (ribbonFromCuts c hc).rotate).sum :=
    (congrArg (pSum _) hlen.symm).trans (pSum_length _)
  rw [hp] at h
  exact h.trans (congrArg c (Fin.ext rfl))

/-- The proper cuts of an actual profile reconstructed from increasing cuts are the
prescribed proper cuts, not just a set producing the same Schur function. -/
theorem mem_partsCuts_rowWord_rotate_of_cuts {q : ℕ} (c : Fin (q + 2) → ℤ)
    (hc : StrictMono c) (h₀ : c 0 = 0) (x : ℕ) :
    x ∈ partsCuts (rowWord (ribbonFromCuts c hc).rotate) ↔
      ∃ j : Fin q, c j.castSucc.succ = (x : ℤ) := by
  rw [partsCuts_image_pSum]
  simp only [List.length_ofFn, rowWord, Nat.add_sub_cancel, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, he⟩
    have h := pSum_of_cuts c hc h₀ (j + 1) (by omega)
    refine ⟨⟨j, hj⟩, ?_⟩
    change c ⟨j + 1, _⟩ = (x : ℤ)
    exact h.symm.trans (by exact_mod_cast he)
  · rintro ⟨j, hj⟩
    refine ⟨j.val, j.isLt, ?_⟩
    have h := pSum_of_cuts c hc h₀ (j.val + 1) (by omega)
    change c ⟨j.val + 1, _⟩ = (x : ℤ) at hj
    exact_mod_cast h.trans hj

/-- The strictly increasing partial sums of a positive word. -/
def wordCuts (β : List ℕ) : Fin (β.length + 1) → ℕ := fun i => pSum β i.val

theorem wordCuts_strictMono {β : List ℕ} (hβ : IsParts β) : StrictMono (wordCuts β) := by
  intro i j hij
  have h := pSum_add_le β hβ hij.le (show j.val ≤ β.length from Nat.lt_succ_iff.mp j.isLt)
  change i.val < j.val at hij
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hij)) h

@[simp] theorem wordCuts_first (β : List ℕ) : wordCuts β 0 = 0 := pSum_zero _
@[simp] theorem wordCuts_last (β : List ℕ) : wordCuts β (Fin.last β.length) = β.sum := pSum_length _

/-- A period record represents the coordinate construction of a particular inner word. -/
def PeriodRepresents {r : ℕ} (B : Period (r + 1)) (ρ : RibbonWord) : Prop :=
  B.d = ρ.val.sum ∧ ∀ x : ℕ, x ∈ partsCuts ρ.val ↔ ∃ j : Fin (r + 1), B.cut j = x

/-- A grid record represents the coordinate construction of a particular outer word. -/
def GridRepresents {m l : ℕ} (t : Grid m l) (outer : RibbonWord) : Prop :=
  m = outer.val.sum ∧ ∀ x : ℕ, x ∈ partsCuts outer.val ↔ ∃ j : Fin l, t.cut j = x

/-- The board's reconstructed native word is the literal ribbon product after reversing
its two input words to the bottom-to-top cut convention. -/
theorem rowWord_parentProfile {r m l : ℕ} (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l)
    {ρ outer : RibbonWord} (hρ : PeriodRepresents B (reverseWord ρ))
    (ht : GridRepresents t (reverseWord outer)) :
    (rowWord (parentProfile B hb t)).reverse = (reverseWord (composeWord outer ρ)).val := by
  let c := parentCuts B hb t
  let hc := parentCuts_mono B hb t
  have h₀ : c 0 = 0 := rfl
  let P := ribbonFromCuts c hc
  have hs := sum_rowWord_rotate_of_cuts c hc h₀
  change ((rowWord P.rotate).sum : ℤ) = parentCuts B hb t (Fin.last _) at hs
  rw [parentCuts_last] at hs
  have hp : IsParts (rowWord P.rotate) := rowWord_pos _
  have hw := sum_compose outer.val.reverse ρ.val.reverse
  have he : (rowWord P.rotate).sum = (compose outer.val.reverse ρ.val.reverse).sum := by
    have hm : m = outer.val.reverse.sum := ht.1
    have hd : B.d = ρ.val.reverse.sum := hρ.1
    rw [hw, ← hm, ← hd]
    exact_mod_cast hs
  have hcuts : partsCuts (rowWord P.rotate) = partsCuts (compose outer.val.reverse ρ.val.reverse) := by
    have hc_prod := partsCuts_compose_eq (reverseWord outer).property.1 (reverseWord ρ).property.2
    change partsCuts (compose outer.val.reverse ρ.val.reverse) = _ at hc_prod
    rw [hc_prod]
    ext x
    change x ∈ partsCuts (rowWord (ribbonFromCuts c hc).rotate) ↔ _
    rw [mem_partsCuts_rowWord_rotate_of_cuts c hc h₀]
    change (∃ i : Fin _, parentCuts B hb t i.castSucc.succ = (x : ℤ)) ↔ _
    rw [mem_parentCuts_proper, mem_compCuts]
    rw [← ht.1, ← hρ.1]
    constructor
    · rintro (⟨p,j,hj⟩ | ⟨j,hj⟩)
      · exact Or.inr ⟨p.val,p.isLt,B.cut j,(hρ.2 _).2 ⟨j,rfl⟩,by exact_mod_cast hj.symm⟩
      · refine Or.inl ⟨t.cut j, (ht.2 _).2 ⟨j, rfl⟩, ?_⟩
        rw [mul_comm]
        exact_mod_cast hj.symm
    · rintro (⟨u,hu,rfl⟩ | ⟨p,hp,z,hz,rfl⟩)
      · obtain ⟨j,hj⟩ := (ht.2 u).1 hu
        exact Or.inr ⟨j, by rw [hj]; simp [mul_comm]⟩
      · obtain ⟨j,hj⟩ := (hρ.2 z).1 hz
        exact Or.inl ⟨⟨p,hp⟩,j,by simp [hj]⟩
  have hh := partsCuts_injective hp (isParts_compose (reverseWord ρ).property.1) he hcuts
  have hr := compose_reverse outer.property.1 ρ.property.1
  change (rowWord P).reverse = (compose outer.val ρ.val).reverse
  rw [hr, ← rowWord_rotate]
  exact hh

private theorem has_proper_cut {β : List ℕ} {l x : ℕ} (hlen : β.length = l + 1) :
    x ∈ partsCuts β ↔ ∃ j : Fin l, pSum β (j.val + 1) = x := by
  rw [partsCuts_image_pSum, hlen, Nat.add_sub_cancel, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, he⟩
  · rintro ⟨j, he⟩
    exact ⟨j.val, Finset.mem_range.mpr j.isLt, he⟩

/-- The grid obtained from the bottom-to-top list of an actual outer word. -/
def gridOfWord (outer : RibbonWord) {m l : ℕ} (hm : outer.val.reverse.sum = m)
    (hl : outer.val.reverse.length = l + 1) : Grid m l where
  cut j := pSum outer.val.reverse (j.val + 1)
  mono := by
    intro i j hij
    change i.val < j.val at hij
    have h := pSum_add_le outer.val.reverse (reverseWord outer).property.1
      (show i.val + 1 ≤ j.val + 1 by omega)
      (show j.val + 1 ≤ outer.val.reverse.length by have := j.isLt; omega)
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) h
  pos := fun j => by
    have h := pSum_add_le outer.val.reverse (reverseWord outer).property.1 (i := 0)
      (Nat.zero_le (j.val + 1))
      (show j.val + 1 ≤ outer.val.reverse.length by have := j.isLt; omega)
    rw [pSum_zero] at h
    omega
  lt := fun j => by
    have h := pSum_add_le outer.val.reverse (reverseWord outer).property.1
      (show j.val + 1 ≤ outer.val.reverse.length by have := j.isLt; omega) le_rfl
    rw [pSum_length, hm] at h
    have hj := j.isLt
    omega
  weight_pos := hm ▸ sum_pos_of_ne_nil (reverseWord outer).property.1
    (reverseWord outer).property.2

theorem gridOfWord_represents (outer : RibbonWord) {m l : ℕ} (hm : outer.val.reverse.sum = m)
    (hl : outer.val.reverse.length = l + 1) :
    GridRepresents (gridOfWord outer hm hl) (reverseWord outer) :=
  ⟨hm.symm, fun _ => has_proper_cut hl⟩

/-- The actual first part and the proper cuts of a nonrow inner word. -/
def periodOfWord (ρ : RibbonWord) {r : ℕ} (_ : ρ.val.reverse.length = r + 2) :
    Period (r + 1) where
  d := ρ.val.reverse.sum
  a := pSum ρ.val.reverse 1
  cut j := pSum ρ.val.reverse (j.val + 1)

theorem periodOfWord_represents (ρ : RibbonWord) {r : ℕ}
    (hl : ρ.val.reverse.length = r + 2) :
    PeriodRepresents (periodOfWord ρ hl) (reverseWord ρ) :=
  ⟨rfl, fun _ => has_proper_cut hl⟩

theorem periodOfWord_valid (ρ : RibbonWord) {r : ℕ}
    (hl : ρ.val.reverse.length = r + 2)
    (hend : pSum ρ.val.reverse (r + 1) + pSum ρ.val.reverse 1 ≤ ρ.val.reverse.sum) :
    (periodOfWord ρ hl).Valid := by
  let t := gridOfWord ρ rfl hl
  exact ⟨t.pos 0, t.mono, rfl, hend⟩

private theorem pSum_one_eq_headD (β : List ℕ) : pSum β 1 = β.headD 0 := by
  cases β <;> simp [pSum]

private theorem pSum_before_last {β : List ℕ} {q : ℕ} (hl : β.length = q + 1) :
    pSum β q + β.getLastD 0 = β.sum := by
  have hq : q < β.length := by omega
  have hne : β ≠ [] := fun h => by simp [h] at hl
  have hlt : β.length - 1 = q := by omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  have hlast : (β.getLast hne) = β[q] := by
    simp only [List.getLast_eq_getElem]
    congr 1
  rw [hlast]
  have h := List.take_succ_eq_append_getElem hq
  rw [List.take_of_length_le hl.le] at h
  have hs := congrArg List.sum h
  simpa only [pSum, List.sum_append, List.sum_singleton] using hs.symm

/-- The first paper-order part is the bottom row, and the top row fills the
remaining distance from the final proper cut. -/
theorem periodOfWord_ends (ρ : RibbonWord) {r : ℕ} (hl : ρ.val.reverse.length = r + 2) :
    (periodOfWord ρ hl).a = ρ.val.getLastD 0 ∧
    (periodOfWord ρ hl).cut (Fin.last r) + ρ.val.headD 0 = (periodOfWord ρ hl).d := by
  constructor
  · change pSum ρ.val.reverse 1 = _
    rw [pSum_one_eq_headD, List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?]
  · change pSum ρ.val.reverse (r + 1) + ρ.val.headD 0 = ρ.val.reverse.sum
    have h := pSum_before_last hl
    simpa only [List.getLastD_eq_getLast?, List.getLast?_reverse, List.headD_eq_head?_getD] using h

/-- Equal widths on a parent board and its literal product are compared in the same
physical complete-generator ring. -/
theorem cellSchur_parentProfile_eq_wordSchur {r m l : ℕ} (B : Period (r + 1))
    (hb : B.Valid) (t : Grid m l) {ρ outer : RibbonWord}
    (hρ : PeriodRepresents B (reverseWord ρ)) (ht : GridRepresents t (reverseWord outer)) :
    cellSchur (thickening B.a (parentProfile B hb t)).cells =
      wordSchur B.a (composeWord outer ρ) := by
  have h := rowWord_parentProfile B hb t hρ ht
  have hrow := congrArg List.reverse h
  simp only [reverseWord, List.reverse_reverse] at hrow
  have hg : ∀ j, (parentProfile B hb t).g j = 0 := fun _ => rfl
  have hp := wordProfile_rowWord (parentProfile B hb t) hg
  have hα : (⟨rowWord (parentProfile B hb t), rowWord_pos _, by simp [rowWord]⟩ : RibbonWord) =
      composeWord outer ρ := Subtype.ext hrow
  rw [hα] at hp
  rw [cellSchur_cells, wordSchur, hp]

/-- To recover literal outer words it suffices to recover the cuts on the actual boundary
board at the recovered common weight and row count. -/
theorem fixed_inner_of_parent_cut_inverse {r : ℕ} (B : Period (r + 1)) (hb : B.Valid)
    {ρ : RibbonWord} (hρ : PeriodRepresents B (reverseWord ρ))
    (hinv : ∀ {m l : ℕ} (t v : Grid m l),
      cellSchur (thickening B.a (parentProfile B hb t)).cells =
        cellSchur (thickening B.a (parentProfile B hb v)).cells → t.cut = v.cut) :
    Function.Injective (fun outer : RibbonWord => wordSchur B.a (composeWord outer ρ)) := by
  intro outer mate he
  have hw := wordWeight_eq_of_wordSchur_eq he
  change (compose outer.val ρ.val).sum = (compose mate.val ρ.val).sum at hw
  rw [sum_compose, sum_compose] at hw
  have heq := Nat.eq_of_mul_eq_mul_right
    (sum_pos_of_ne_nil ρ.property.1 ρ.property.2) hw
  have hw' : mate.val.reverse.sum = outer.val.reverse.sum := by
    simpa only [List.sum_reverse] using heq.symm
  have llen (β : RibbonWord) : ∃ k, β.val.reverse.length = k + 1 := by
    refine ⟨β.val.reverse.length - 1, ?_⟩
    have hpos := List.length_pos_iff.mpr (reverseWord β).property.2
    change 0 < β.val.reverse.length at hpos
    omega
  obtain ⟨l, hl⟩ := llen outer
  obtain ⟨k, hk⟩ := llen mate
  let t := gridOfWord outer rfl hl
  let v := gridOfWord mate hw' hk
  have he' := (cellSchur_parentProfile_eq_wordSchur B hb t hρ
    (gridOfWord_represents outer rfl hl)).trans
    (he.trans (cellSchur_parentProfile_eq_wordSchur B hb v hρ
      (gridOfWord_represents mate hw' hk)).symm)
  simp only [cellSchur_cells] at he'
  have hlk : l = k := by
    have h := (Profile.rows_eq_of_schur_eq he').1
    change outer.val.reverse.sum * (r + 1) + l = outer.val.reverse.sum * (r + 1) + k at h
    exact Nat.add_left_cancel h
  subst k
  have hc := hinv t v (by simpa only [cellSchur_cells] using he')
  have hcuts : partsCuts outer.val.reverse = partsCuts mate.val.reverse := by
    ext x
    change x ∈ partsCuts (reverseWord outer).val ↔ x ∈ partsCuts (reverseWord mate).val
    rw [(gridOfWord_represents outer rfl hl).2, (gridOfWord_represents mate hw' hk).2]
    change (∃ j, t.cut j = x) ↔ ∃ j, v.cut j = x
    rw [hc]
  apply Subtype.ext
  have h := partsCuts_injective (reverseWord outer).property.1 (reverseWord mate).property.1
    hw'.symm hcuts
  exact (List.reverse_inj.mp h)

end SkewRibbonThickening
