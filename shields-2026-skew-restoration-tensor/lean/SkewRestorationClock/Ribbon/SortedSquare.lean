/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/SortedSquare.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.BlockFactor

/-!
# Components of an order-paired weak square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "Splitting at returns to zero of the weak height gives
positive components, isolated common flags (units) and vacancies.  A positive component ... is a
whole connected diagram."

Let `e : C ≃ I` pair the selected columns with the selected rows in increasing order, and suppose
each column is at most its row (the weak height is nonnegative).  A column `s` is a *start* when the
row of every earlier column precedes it (a cut before `s`).  The component of a column is the number
of starts at or before it.  Then:

* `sorted_cut`: every row of an earlier component precedes every column of a later one;
* `sorted_succ`: for consecutive columns of one component, the later column is at most the row of
  the earlier one (the weak height is positive inside);
* `weakFactor_of_sorted`: the determinant of the selected square factors into irreducible functions.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

section Sorted

variable {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)

/-- A column `s` is a start when the row of every earlier column precedes it. -/
def IsStart (s : C) : Prop :=
  ∀ c : C, ((c : Fin (m + 1)) : ℕ) < (s : Fin (m + 1)) →
    ((e c : Fin (m + 1)) : ℕ) < (s : Fin (m + 1))

open Classical in
/-- The component index of a column: the number of starts at or before it. -/
noncomputable def compIdx (c : C) : ℕ :=
  (Finset.univ.filter fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧ IsStart e s).card

variable {e}

theorem compIdx_mono {c c' : C} (h : ((c : Fin (m + 1)) : ℕ) ≤ (c' : Fin (m + 1))) :
    compIdx e c ≤ compIdx e c' := by
  classical
  unfold compIdx
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨le_trans hs.1 h, hs.2⟩

/-- **Every row of an earlier component precedes every column of a later one.** -/
theorem sorted_cut (c c' : C) (h : compIdx e c < compIdx e c') :
    ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := by
  classical
  have hle : ((c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) := by
    by_contra hn
    have := compIdx_mono (e := e) (not_lt.mp hn)
    omega
  unfold compIdx at h
  obtain ⟨s, hs, hsn⟩ : ∃ s ∈ Finset.univ.filter
      (fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c' : Fin (m + 1)) ∧ IsStart e s),
      s ∉ Finset.univ.filter
        (fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧ IsStart e s) := by
    by_contra hno
    push Not at hno
    have : Finset.univ.filter (fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c' : Fin (m + 1)) ∧
        IsStart e s) ⊆ Finset.univ.filter
          (fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧ IsStart e s) :=
      fun s hs => hno s hs
    have := Finset.card_le_card this
    omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hs hsn
  have hcs : ((c : Fin (m + 1)) : ℕ) < (s : Fin (m + 1)) := by
    by_contra hn
    exact hsn (not_lt.mp hn) hs.2
  have := hs.2 c hcs
  omega

/-- **The weak height is positive inside a component.**  For consecutive columns `c < c'` of one
component the later column is at most the row of the earlier one. -/
theorem sorted_succ
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (c c' : C) (hb : compIdx e c = compIdx e c')
    (hlt : ((c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (hno : ∀ d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((d : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)) → False) :
    ((c' : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ) := by
  classical
  have hns : ¬ IsStart e c' := by
    intro hst
    have hsub : Finset.univ.filter (fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧
        IsStart e s) ⊂ Finset.univ.filter
          (fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c' : Fin (m + 1)) ∧ IsStart e s) := by
      refine Finset.ssubset_iff_of_subset (fun s hs => ?_) |>.mpr ⟨c', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨by omega, hs.2⟩
      · simp [hst]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro h; omega
    have := Finset.card_lt_card hsub
    unfold compIdx at hb
    omega
  unfold IsStart at hns
  push Not at hns
  obtain ⟨d, hd, hnd⟩ := hns
  have hdc : ((d : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) := by
    by_contra hn
    exact hno d (by omega) hd
  have : ((e d : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ) := by
    rcases Nat.lt_or_ge ((d : Fin (m + 1)) : ℕ) ((c : Fin (m + 1)) : ℕ) with h | h
    · exact (he d c h).le
    · have : d = c := Subtype.ext (Fin.ext (by omega))
      rw [this]
  omega

/-- **A component, enumerated increasingly.**  The columns of the component of `c0` are
`φ 0 < ⋯ < φ n`, and each is at most the row of its predecessor. -/
theorem component_enum
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) (c0 : C) :
    ∃ (n : ℕ) (φ : Fin (n + 1) ≃o {c : C // compIdx e c = compIdx e c0}),
      ∀ t : Fin n, (((φ t.succ).1 : C) : Fin (m + 1)).val ≤
        ((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ) := by
  classical
  let F := {c : C // compIdx e c = compIdx e c0}
  have hcard : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨⟨c0, rfl⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card F = n + 1 := ⟨Fintype.card F - 1, by omega⟩
  let φ : Fin (n + 1) ≃o F := Fintype.orderIsoFinOfCardEq F hn
  refine ⟨n, φ, ?_⟩
  intro t
  refine sorted_succ he (φ t.castSucc).1 (φ t.succ).1
    (((φ t.castSucc).2).trans ((φ t.succ).2).symm)
    (by exact φ.strictMono (Fin.castSucc_lt_succ)) ?_
  intro d hd1 hd2
  have h1 : compIdx e (φ t.castSucc).1 ≤ compIdx e d := compIdx_mono hd1.le
  have h2 : compIdx e d ≤ compIdx e (φ t.succ).1 := compIdx_mono hd2.le
  have h3 := (φ t.castSucc).2
  have h4 := (φ t.succ).2
  have hdF : compIdx e d = compIdx e c0 := by omega
  obtain ⟨s, hs⟩ := φ.surjective ⟨d, hdF⟩
  have a1 : (φ t.castSucc) < φ s := by
    rw [hs]; exact Subtype.coe_lt_coe.mp (by exact hd1)
  have a2 : φ s < φ t.succ := by
    rw [hs]; exact Subtype.coe_lt_coe.mp (by exact hd2)
  have b1 := φ.lt_iff_lt.mp a1
  have b2 := φ.lt_iff_lt.mp a2
  rw [Fin.lt_def] at b1 b2
  simp only [Fin.val_castSucc, Fin.val_succ] at b1 b2
  omega

/-- **An order-paired weak square factors into connected whole functions and units.**  If `e`
pairs the selected columns with the selected rows in increasing order and each column is at most its
row, the determinant of the selected square of `M_H` is a product of irreducible functions. -/
theorem weakFactor_of_sorted
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) : WeakFactor e := by
  classical
  refine weakFactor_of_components e (compIdx e) (fun c d hcd => he c d hcd) sorted_cut ?_
  intro k hk'
  obtain ⟨c0, -, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨n, φ, hint⟩ := component_enum he c0
  have hpos_lt : ∀ i j : Fin (n + 1), i < j →
      (((φ i).1 : C) : Fin (m + 1)).val < (((φ j).1 : C) : Fin (m + 1)).val := fun i j hij => by
    have := φ.strictMono hij
    exact this
  by_cases hu : n = 0 ∧ (((φ 0).1 : C) : Fin (m + 1)).val = ((e (φ 0).1 : Fin (m + 1)) : ℕ)
  · left
    obtain ⟨hn0, hu⟩ := hu
    refine ⟨(φ 0).1, (φ 0).2, ?_, hu.symm⟩
    intro c hc
    obtain ⟨s, hs⟩ := φ.surjective ⟨c, hc⟩
    have : s = 0 := Fin.ext (by have := s.2; omega)
    subst this
    exact congrArg Subtype.val hs.symm
  · right
    refine ⟨n, φ, hint, ?_⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have := hweak (φ 0).1
      have : ¬ ((((φ 0).1 : C) : Fin (m + 1)).val = ((e (φ 0).1 : Fin (m + 1)) : ℕ)) :=
        fun h => hu ⟨h0, h⟩
      omega
    · have h1 := hint ⟨0, h0⟩
      have h2 := hpos_lt 0 ⟨1, by omega⟩ (by simp [Fin.lt_def])
      simp only [Fin.succ_mk, Fin.castSucc_mk] at h1
      have h1' : (((φ ⟨1, by omega⟩).1 : C) : Fin (m + 1)).val ≤
          ((e (φ ⟨0, by omega⟩).1 : Fin (m + 1)) : ℕ) := h1
      have : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
      rw [this] at h1'
      omega

end Sorted

end SkewRestorationClock.Ribbon
