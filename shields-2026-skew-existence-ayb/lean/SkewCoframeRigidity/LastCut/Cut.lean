/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Cut.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Heights

/-!
# Common prefixes and strict blocks of increasing arrays

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:last-common-cut`).

Two increasing arrays with the same labels up to a bound agree on the entries up to that bound
(`agree_of_sets`).  After a cut, the entries up to the next cut form a strict component
(`exists_block`): a one-by-one unit, or a normalized connected block.

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap

/-- The number of entries of an array at most `c`. -/
def cnt (f : ℕ → ℤ) (n : ℕ) (c : ℤ) : ℕ := ((Finset.range n).filter fun l => f l ≤ c).card

lemma cnt_le (f : ℕ → ℤ) (n : ℕ) (c : ℤ) : cnt f n c ≤ n := by
  unfold cnt
  calc _ ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

section Agreement

variable {n m : ℕ} {f f' : ℕ → ℤ}

/-- One half of agreement: an entry below the bound that is among the first `cnt f` entries of
`f` is the same entry of `f'`. -/
lemma agree_aux (hf : ∀ i j, i < j → j < n → f i < f j) (hf' : ∀ i j, i < j → j < m → f' i < f' j)
    {c : ℤ} (hset : ∀ q, q ≤ c → ((∃ l, l < n ∧ f l = q) ↔ (∃ l, l < m ∧ f' l = q))) :
    ∀ l, l < cnt f n c → l < cnt f' m c ∧ f l = f' l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    have hln : l < n := lt_of_lt_of_le hl (cnt_le f n c)
    have hfl : f l ≤ c := (lt_cnt_iff hf c hln).mpr hl
    obtain ⟨l', hl'm, hl'⟩ := (hset (f l) hfl).mp ⟨l, hln, rfl⟩
    rcases lt_trichotomy l' l with hlt | heq | hgt
    · exfalso
      have h1 := (ih l' hlt (by omega)).2
      have h2 := hf l' l hlt hln
      omega
    · subst heq
      exact ⟨(lt_cnt_iff hf' c hl'm).mp (by rw [hl']; exact hfl), hl'.symm⟩
    · exfalso
      have h1 : f' l < f l := by rw [← hl']; exact hf' l l' hgt hl'm
      have hlm : l < m := by omega
      obtain ⟨l'', hl''n, hl''⟩ := (hset (f' l) (by omega)).mpr ⟨l, hlm, rfl⟩
      have hlt : l'' < l := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with h | h
        · subst h; omega
        · have := hf l l'' h hl''n
          omega
      have h2 := (ih l'' hlt (by omega)).2
      have h3 := hf' l'' l hlt hlm
      omega

/-- Arrays with the same labels at most `c` have the same number of entries at most `c`, and agree
on them. -/
lemma agree_of_sets (hf : ∀ i j, i < j → j < n → f i < f j)
    (hf' : ∀ i j, i < j → j < m → f' i < f' j) {c : ℤ}
    (hset : ∀ q, q ≤ c → ((∃ l, l < n ∧ f l = q) ↔ (∃ l, l < m ∧ f' l = q))) :
    cnt f n c = cnt f' m c ∧ ∀ l, l < cnt f n c → f l = f' l := by
  have h1 := agree_aux hf hf' hset
  have h2 := agree_aux hf' hf (fun q hq => (hset q hq).symm)
  have hle : cnt f n c ≤ cnt f' m c := by
    by_contra h
    have := (h1 (cnt f' m c) (by omega)).1
    omega
  have hge : cnt f' m c ≤ cnt f n c := by
    by_contra h
    have := (h2 (cnt f n c) (by omega)).1
    omega
  exact ⟨le_antisymm hle hge, fun l hl => (h1 l hl).2⟩

end Agreement


section Block

variable {p : ℕ} (A : Arr p)

/-- Failing to be a cut at `u` means column `u` is not to the right of the last row before it. -/
lemma col_le_row_of_not_cut {u : ℕ} (hu0 : 0 < u) (hu : ¬ A.toBlk.Cut u) :
    u < p ∧ A.y u ≤ A.x (u - 1) := by
  simp only [Blk.Cut, not_forall, not_lt] at hu
  obtain ⟨i, j, hi, hj, hjp, hle⟩ := hu
  have hup : u < p := by omega
  refine ⟨hup, ?_⟩
  have h1 : A.y u ≤ A.y j := by
    rcases eq_or_lt_of_le hj with h | h
    · rw [h]
    · exact (A.y_lt u j h hjp).le
  have h2 : A.x i ≤ A.x (u - 1) := by
    rcases eq_or_lt_of_le (show i ≤ u - 1 by omega) with h | h
    · rw [h]
    · exact (A.x_lt i (u - 1) h (by omega)).le
  omega

/-- After a cut at `v`, the entries up to the next cut form a strict component: a one-by-one unit
or a normalized connected block, translated to start at the column `A.y v`. -/
theorem exists_block {v : ℕ} (hv : v < p) :
    ∃ E : Component, v + (E.size + 1) ≤ p ∧ A.toBlk.Cut (v + (E.size + 1)) ∧
      ∀ l, l < E.size + 1 →
        A.x (v + l) = A.y v + E.blk.x l ∧ A.y (v + l) = A.y v + E.blk.y l := by
  classical
  have hex : ∃ w, v < w ∧ w ≤ p ∧ A.toBlk.Cut w :=
    ⟨p, hv, le_rfl, fun i j hi hj hjp => by omega⟩
  let w := Nat.find hex
  have hw : v < w ∧ w ≤ p ∧ A.toBlk.Cut w := Nat.find_spec hex
  have hmin : ∀ u, v < u → u < w → u < p ∧ A.y u ≤ A.x (u - 1) := by
    intro u hvu huw
    apply col_le_row_of_not_cut A (by omega)
    intro hc
    exact Nat.find_min hex huw ⟨hvu, by omega, hc⟩
  by_cases hu : w = v + 1 ∧ A.x v = A.y v
  · refine ⟨Component.unit, ?_, ?_, ?_⟩
    · simp only [Component.size]; omega
    · simp only [Component.size]; rw [show v + (0 + 1) = w by omega]; exact hw.2.2
    · intro l hl
      simp only [Component.size] at hl
      have : l = 0 := by omega
      subst this
      simp only [Component.blk, unitBlk, add_zero]
      exact ⟨hu.2, trivial⟩
  · have hlen : w - v - 1 + 1 = w - v := by omega
    let J : Flags (w - v - 1) :=
      { x := fun i => A.x (v + i) - A.y v
        y := fun i => A.y (v + i) - A.y v
        x_strictMono := by
          intro i j hij
          have := A.x_lt (v + i) (v + j) (by simpa using hij) (by have := j.isLt; omega)
          simp only; omega
        y_strictMono := by
          intro i j hij
          have := A.y_lt (v + i) (v + j) (by simpa using hij) (by have := j.isLt; omega)
          simp only; omega
        y_zero := by simp
        diag_pos := by
          intro i
          have hi := i.isLt
          by_cases hlast : (i : ℕ) = w - v - 1
          · by_cases hone : w = v + 1
            · have hxy : A.x v ≠ A.y v := fun h => hu ⟨hone, h⟩
              have hi0 : (i : ℕ) = 0 := by omega
              rw [hi0, add_zero]
              have := A.feas v hv
              omega
            · have h1 := (hmin (w - 1) (by omega) (by omega)).2
              have h2 := A.feas (w - 1) (by omega)
              have h3 := A.x_lt (w - 2) (w - 1) (by omega) (by omega)
              have e : v + (i : ℕ) = w - 1 := by omega
              rw [e]
              have e2 : w - 1 - 1 = w - 2 := by omega
              rw [e2] at h1
              omega
          · have h1 := (hmin (v + i + 1) (by omega) (by omega)).2
            have h3 := A.y_lt (v + i) (v + i + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at h1
            omega
        adjacent := by
          intro i
          have hi := i.isLt
          simp only [Fin.val_succ, Fin.val_castSucc]
          have h1 := (hmin (v + i + 1) (by omega) (by omega)).2
          simp only [Nat.add_sub_cancel] at h1
          have e : v + (i + 1) = v + i + 1 := by omega
          rw [e]
          omega }
    refine ⟨Component.block J, ?_, ?_, ?_⟩
    · simp only [Component.size]; omega
    · simp only [Component.size]
      rw [show v + (w - v - 1 + 1) = w by omega]
      exact hw.2.2
    · intro l hl
      have hl' : l < w - v - 1 + 1 := hl
      have hx := flagsBlk_x J ⟨l, hl'⟩
      have hy := flagsBlk_y J ⟨l, hl'⟩
      change A.x (v + l) = A.y v + (flagsBlk J).x l ∧ A.y (v + l) = A.y v + (flagsBlk J).y l
      rw [hx, hy]
      change A.x (v + l) = A.y v + (A.x (v + l) - A.y v) ∧
        A.y (v + l) = A.y v + (A.y (v + l) - A.y v)
      omega

end Block


end SkewCoframeRigidity.LastCut

namespace SkewCoframeRigidity.RowCap.Component

open SkewCoframeRigidity.LastCut

/-- Equal components have the same size and the same increasing blocks. -/
lemma same_blk {E E' : Component} (h : E.Same E') :
    ∃ _ : E.size = E'.size, ∀ l, l < E.size + 1 →
      E.blk.x l = E'.blk.x l ∧ E.blk.y l = E'.blk.y l := by
  cases E with
  | unit =>
    cases E' with
    | unit => exact ⟨rfl, fun l _ => ⟨rfl, rfl⟩⟩
    | block L => exact h.elim
  | block J =>
    cases E' with
    | unit => exact h.elim
    | block L =>
      obtain ⟨e, hx, hy⟩ := h
      refine ⟨e, fun l hl => ?_⟩
      subst e
      have h1 := flagsBlk_x J ⟨l, hl⟩
      have h2 := flagsBlk_x L ⟨l, hl⟩
      have h3 := flagsBlk_y J ⟨l, hl⟩
      have h4 := flagsBlk_y L ⟨l, hl⟩
      change (flagsBlk J).x l = (flagsBlk L).x l ∧ (flagsBlk J).y l = (flagsBlk L).y l
      rw [h1, h2, h3, h4]
      exact ⟨by simpa using hx ⟨l, hl⟩, by simpa using hy ⟨l, hl⟩⟩

end SkewCoframeRigidity.RowCap.Component
