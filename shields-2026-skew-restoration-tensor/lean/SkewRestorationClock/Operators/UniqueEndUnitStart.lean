/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndUnitStart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndPoly
import SkewRestorationClock.Operators.UniqueEndWindow
import SkewRestorationClock.Operators.UpperWitnesses
import SkewRestorationClock.Ribbon.Homog.UnitPole

/-!
# Units of a head from the strict upper triangle

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `d = 0`): "identical strict upper triangles already identify all
positive components by their extreme intervals and rows, so the diagonal changes count isolated
units directly", and «The two readings of the Jacobi--Trudi determinant»: "A unit is visible on the
diagonal."

* `exists_strict_upper`: a selected column `c` with `c < e c` has a nonzero entry `L[c, y]`, `y > c`
  (the entry against the last row of its component).
* `unit_iff_no_upper`: for a head, `x` is a start of the color `1` (a unit) exactly when the column
  `x` is selected and the row `x` of the head has no nonzero entry above the diagonal.
* `unit_diff_eq_diag`: two heads with the same strict upper triangle have `n_1(x) - n_0(x) =
  L_1(x, x) - L_0(x, x)` for the unit indicators `n_i`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog PowerSeries Matrix

section Gen

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}

theorem exists_strict_upper (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (c : C)
    (hlt : ((c : Fin (m + 1)) : ℕ) < ((e c : Fin (m + 1)) : ℕ)) :
    ∃ y : Fin (m + 1), ((c : Fin (m + 1)) : ℕ) < (y : ℕ) ∧ L c y ≠ 0 := by
  classical
  obtain ⟨n, φ, hr, hc', hle, hint⟩ := component_data e he hweak c
  obtain ⟨i, hi⟩ := φ.surjective ⟨c, rfl⟩
  have hi' : (φ i).1 = c := congrArg Subtype.val hi
  refine ⟨(e (φ (Fin.last n)).1 : Fin (m + 1)), ?_, ?_⟩
  · have h1 : (φ i).1 ≤ (φ (Fin.last n)).1 := φ.monotone (Fin.le_last i)
    rw [hi'] at h1
    have h2 : ((e c : Fin (m + 1)) : ℕ) ≤ ((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) := by
      rcases h1.lt_or_eq with h | h
      · exact (he _ _ h).le
      · exact (congrArg (fun z : C => ((e z : Fin (m + 1)) : ℕ)) h).le
    omega
  · have := inv_entry_ne_zero hL e (compIdx e) (fun c c' h => sorted_cut c c' h) (compIdx e c)
      n φ.toEquiv hr hc' hle hint i (Fin.last n)
    have hi'' : (φ.toEquiv i).1 = c := hi'
    rw [hi''] at this
    exact this

end Gen

theorem posBlock_col_lt {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) {k : ℕ} (P : PosBlock e k)
    (t : Fin (P.n + 1)) :
    (((P.φ t).1 : C) : Fin (m + 1)).val < ((e (P.φ t).1 : Fin (m + 1)) : ℕ) := by
  induction t using Fin.cases with
  | zero => exact P.hpos
  | succ s =>
    have h1 := P.hint s
    have h2 : ((e (P.φ s.castSucc).1 : Fin (m + 1)) : ℕ) < ((e (P.φ s.succ).1 : Fin (m + 1)) : ℕ) :=
      he _ _ (P.φ.strictMono (Fin.castSucc_lt_succ))
    omega

/-- **A unit of a head is a selected column with no entry above the diagonal in its row.** -/
theorem unit_iff_no_upper {w : ℕ} (H : HeadBoard w) (x : Fin (w + 1)) :
    (x : ℕ) ∈ startsColor H.e 1 ↔ x ∈ H.C ∧ ∀ y : Fin (w + 1), (x : ℕ) < (y : ℕ) → H.L x y = 0 := by
  classical
  rw [mem_startsUnit H.he H.hweak]
  constructor
  · rintro ⟨c, hc, hec⟩
    have hcx : (c : Fin (w + 1)) = x := Fin.ext hc
    refine ⟨hcx ▸ c.2, fun y hxy => ?_⟩
    by_contra hne
    rcases upper_entry_cases H x y hxy with h | ⟨k, P, t, t', q, hx, hy, -⟩
    · exact hne h
    · have hlt := posBlock_col_lt H.he P t
      have hct : (P.φ t).1 = c := Subtype.ext (Fin.ext (by rw [hx, hc]))
      rw [hct] at hlt
      omega
  · rintro ⟨hx, hup⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    have hw := H.hweak ⟨x, hx⟩
    by_contra hne
    have hlt : (((⟨x, hx⟩ : H.C) : Fin (w + 1)) : ℕ) < ((H.e ⟨x, hx⟩ : Fin (w + 1)) : ℕ) := by
      simp only at hw ⊢
      omega
    obtain ⟨y, hy1, hy2⟩ := exists_strict_upper H.e H.he H.hweak H.hL ⟨x, hx⟩ hlt
    exact hy2 (hup y hy1)

/-- **Two heads with the same strict upper triangle: the unit indicators change by the diagonal.** -/
theorem unit_diff_eq_diag {w : ℕ} (H1 H0 : HeadBoard w)
    (hup : ∀ x y : Fin (w + 1), x < y → H1.L x y = H0.L x y) (x : Fin (w + 1)) :
    (if (x : ℕ) ∈ startsColor H1.e 1 then (1 : LambdaField) else 0) -
        (if (x : ℕ) ∈ startsColor H0.e 1 then 1 else 0) = H1.L x x - H0.L x x := by
  classical
  have fl : ∀ H : HeadBoard w, H.L x x = (if x ∈ H.C then 1 else 0) -
      ∑ y ∈ Finset.univ.filter (fun y : Fin (w + 1) => x < y), H.L x y * mulMat w jtSeries y x := by
    intro H
    have h1 := H.hL.flags_left x
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin (w + 1) => x < y)] at h1
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin (w + 1) => ¬ x < y), H.L x y * mulMat w jtSeries y x
        = H.L x x := by
      rw [Finset.sum_eq_single x]
      · rw [mulMat_apply]; simp [jtSeries]
      · intro y hy hyx
        have hyx' : ¬ x < y := by simpa using hy
        have : y < x := lt_of_le_of_ne (not_lt.mp hyx') hyx
        rw [mulMat_lower' jtSeries this, mul_zero]
      · intro h; simp at h
    rw [h2] at h1
    linear_combination h1
  rw [fl H1, fl H0]
  have hs : ∑ y ∈ Finset.univ.filter (fun y : Fin (w + 1) => x < y), H1.L x y * mulMat w jtSeries y x =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (w + 1) => x < y), H0.L x y * mulMat w jtSeries y x := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hup x y (by simpa using hy)]
  rw [hs]
  have u1 := unit_iff_no_upper H1 x
  have u0 := unit_iff_no_upper H0 x
  by_cases hrow : ∀ y : Fin (w + 1), (x : ℕ) < (y : ℕ) → H1.L x y = 0
  · have hrow0 : ∀ y : Fin (w + 1), (x : ℕ) < (y : ℕ) → H0.L x y = 0 := fun y hy => by
      rw [← hup x y hy]; exact hrow y hy
    have hA : (x : ℕ) ∈ startsColor H1.e 1 ↔ x ∈ H1.C := by
      rw [u1]; exact ⟨fun h => h.1, fun h => ⟨h, hrow⟩⟩
    have hB : (x : ℕ) ∈ startsColor H0.e 1 ↔ x ∈ H0.C := by
      rw [u0]; exact ⟨fun h => h.1, fun h => ⟨h, hrow0⟩⟩
    simp only [hA, hB]
    ring
  · push Not at hrow
    obtain ⟨y, hy, hne⟩ := hrow
    have hC1 : x ∈ H1.C := by
      by_contra h; exact hne (H1.hL.row_eq_zero x h y)
    have hC0 : x ∈ H0.C := by
      by_contra h; exact (hup x y hy ▸ hne) (H0.hL.row_eq_zero x h y)
    have hA : ¬ (x : ℕ) ∈ startsColor H1.e 1 := by
      rw [u1]; rintro ⟨-, h⟩; exact hne (h y hy)
    have hB : ¬ (x : ℕ) ∈ startsColor H0.e 1 := by
      rw [u0]; rintro ⟨-, h⟩; exact hne (by rw [hup x y hy]; exact h y hy)
    rw [if_neg hA, if_neg hB, if_pos hC1, if_pos hC0]
    ring

/-- **A diagonal entry of a head with no entry above it in its row is the unit indicator.** -/
theorem head_diag_unit {w : ℕ} (H : HeadBoard w) (x : Fin (w + 1))
    (hrow : ∀ y : Fin (w + 1), (x : ℕ) < (y : ℕ) → H.L x y = 0) :
    H.L x x = if (x : ℕ) ∈ startsColor H.e 1 then 1 else 0 := by
  classical
  have h1 := H.hL.flags_left x
  rw [Matrix.mul_apply] at h1
  have h2 : ∑ y : Fin (w + 1), H.L x y * mulMat w jtSeries y x = H.L x x := by
    rw [Finset.sum_eq_single x]
    · rw [mulMat_apply]; simp [jtSeries]
    · intro y _ hyx
      rcases lt_or_gt_of_ne hyx with hl | hl
      · rw [mulMat_lower' jtSeries hl, mul_zero]
      · rw [hrow y hl, zero_mul]
    · intro h; simp at h
  rw [h2] at h1
  rw [h1]
  have := unit_iff_no_upper H x
  by_cases hC : x ∈ H.C
  · rw [if_pos hC, if_pos (this.mpr ⟨hC, hrow⟩)]
  · rw [if_neg hC, if_neg (fun h => hC (this.mp h).1)]

section Window

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **The unit starts of a head are those of the board.** -/
theorem ofWindow_startUnit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (x : ℕ) :
    x ∈ startsColor (HeadBoard.ofWindow he hweak hL hw hc1 hc2).e 1 ↔
      (a + x ∈ startsColor e 1 ∧ x < w + 1) := by
  have hb1 := balanced_of_isCut he hweak hL hc1
  have hb2 := balanced_of_isCut he hweak hL hc2
  have hwin := hwin_of_balanced hweak hb1 hb2
  constructor
  · intro h'
    have := (startsColor_window hw hwin hb1 hb2 1 (a + x)).mpr ⟨x, h', rfl⟩
    exact ⟨this.1, by omega⟩
  · rintro ⟨hx, hxw⟩
    obtain ⟨y, hy, hyx⟩ := (startsColor_window hw hwin hb1 hb2 1 (a + x)).mp
      ⟨hx, by omega, by omega⟩
    have : y = x := by omega
    subst this
    exact hy

end Window

end SkewRestorationClock.Operators
