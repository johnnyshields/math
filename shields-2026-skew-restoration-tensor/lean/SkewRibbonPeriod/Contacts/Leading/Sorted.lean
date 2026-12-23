-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Sorted.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Sorted.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Sorted.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.WeakSign
import SkewRibbonPeriod.Contacts.Leading.Desc
import SkewRibbonPeriod.Contacts.Leading.Counts

/-!
# Weak boards of finite label sets and their simultaneous signs

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Weak Jacobi--Trudi signs"
(`lem:weak-sign`) as consumed by `lem:contact-leading` (`app:contacts`).

A pair of label sets `(R, C)` with equal cardinality is *feasible* when no threshold has more
columns above it than rows; read in decreasing order the rows then dominate the columns entrywise.
`sdet hr R C` is the determinant of the sorted board, `seta R C` its exponent `η`, and
`exists_hr` produces one real generator function `hr` for which a finite family of feasible
pairs has `(-1)^η det > 0` together.  `seta R C + tri n = Pc R C`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset Polynomial

/-- Feasibility of the sorted board: no threshold has more columns above it than rows. -/
def Feas (R C : Finset ℤ) : Prop :=
  C.card = R.card ∧ ∀ x : ℤ, (C.filter (fun y => x ≤ y)).card ≤ (R.filter (fun y => x ≤ y)).card

/-- The determinant of the sorted board with row set `R` and column set `C`. -/
noncomputable def sdet (hr : ℤ → ℝ) (R C : Finset ℤ) : ℝ :=
  if h : C.card = R.card then (board hr (desc R rfl) (desc C h)).det else 0

/-- The exponent `η` of the sorted board with row set `R` and column set `C`. -/
noncomputable def seta (R C : Finset ℤ) : ℕ :=
  if h : C.card = R.card then negLexExp (desc R rfl) (desc C h) else 0

theorem sdet_eq (hr : ℤ → ℝ) {R C : Finset ℤ} {n : ℕ} (hR : R.card = n) (hC : C.card = n) :
    sdet hr R C = (board hr (desc R hR) (desc C hC)).det := by
  subst hR
  simp [sdet, hC]

theorem seta_eq {R C : Finset ℤ} {n : ℕ} (hR : R.card = n) (hC : C.card = n) :
    seta R C = negLexExp (desc R hR) (desc C hC) := by
  subst hR
  simp [seta, hC]

/-- Rows dominate columns entrywise in the sorted boards of a feasible pair. -/
theorem feas_le {R C : Finset ℤ} {n : ℕ} (hR : R.card = n) (hC : C.card = n)
    (hf : ∀ x : ℤ, (C.filter (fun y => x ≤ y)).card ≤ (R.filter (fun y => x ≤ y)).card)
    (i : Fin n) : desc C hC i ≤ desc R hR i := by
  by_contra hlt
  push Not at hlt
  set x := desc C hC i with hx
  have h1 : i.val + 1 ≤ (C.filter (fun y => x ≤ y)).card := by
    have hsub : (Finset.Iic i).image (desc C hC) ⊆ C.filter (fun y => x ≤ y) := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨desc_mem hC j, (desc_strictAnti hC).antitone (mem_Iic.mp hj)⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ (desc_injective hC), Fin.card_Iic] at this
    exact this
  have h2 : (R.filter (fun y => x ≤ y)).card ≤ i.val := by
    have hsub : R.filter (fun y => x ≤ y) ⊆ (Finset.Iio i).image (desc R hR) := by
      intro s hs
      obtain ⟨hsR, hxs⟩ := mem_filter.mp hs
      obtain ⟨j, rfl⟩ := exists_desc_eq hR hsR
      refine mem_image.mpr ⟨j, mem_Iio.mpr ?_, rfl⟩
      by_contra hji
      push Not at hji
      have := (desc_strictAnti hR).antitone hji
      omega
    have := card_le_card hsub
    rwa [card_image_of_injective _ (desc_injective hR), Fin.card_Iio] at this
  have := hf x
  omega

/-- The number of pairs `i < j` of `Fin n`. -/
def tri (n : ℕ) : ℕ := ∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0

theorem Pc_eq_sum {R C : Finset ℤ} {n : ℕ} (hR : R.card = n) (hC : C.card = n) :
    Pc R C = ∑ i : Fin n, ∑ j : Fin n, if desc C hC j < desc R hR i then 1 else 0 := by
  have hRi : R = (Finset.univ : Finset (Fin n)).image (desc R hR) := by
    ext s
    simp [mem_iff_desc hR s]
  have hCi : ∀ x, cL C x = ∑ j : Fin n, if desc C hC j < x then 1 else 0 := by
    intro x
    unfold cL
    have : C.filter (fun s => s < x) =
        ((Finset.univ : Finset (Fin n)).filter (fun j => desc C hC j < x)).image (desc C hC) := by
      ext s
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hs, hlt⟩
        obtain ⟨j, rfl⟩ := exists_desc_eq hC hs
        exact ⟨j, hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨desc_mem hC j, hj⟩
    rw [this, card_image_of_injective _ (desc_injective hC), Finset.card_filter]
  unfold Pc
  conv_lhs => rw [hRi]
  rw [sum_image (fun a _ b _ h => desc_injective hR h)]
  exact sum_congr rfl fun i _ => hCi _

/-- `η + tri = #positive entries` on a feasible pair. -/
theorem negLexExp_add_tri {n : ℕ} (u v : Fin n → ℤ) (hu : StrictAnti u) (hf : ∀ i, v i ≤ u i) :
    negLexExp u v + tri n = ∑ i : Fin n, ∑ j : Fin n, if v j < u i then 1 else 0 := by
  unfold negLexExp tri
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hji : j ≤ i
  · by_cases hv : v j < u i
    · simp [hji, hv, not_lt.mpr hji]
    · simp [hji, hv, not_lt.mpr hji]
  · have hij : i < j := lt_of_not_ge hji
    have : v j < u i := lt_of_le_of_lt (hf j) (hu hij)
    simp [hji, this, hij]

theorem seta_add_tri {R C : Finset ℤ} {n : ℕ} (hR : R.card = n) (hC : C.card = n)
    (hf : ∀ x : ℤ, (C.filter (fun y => x ≤ y)).card ≤ (R.filter (fun y => x ≤ y)).card) :
    seta R C + tri n = Pc R C := by
  rw [seta_eq hR hC, Pc_eq_sum hR hC]
  exact negLexExp_add_tri _ _ (desc_strictAnti hR) (feas_le hR hC hf)

/-- Eventual positivity of one signed weak determinant at the specialization `h_k = -T^{B^k}`. -/
theorem weak_sign_eventually (ν : ℝ) (hν : 0 < ν) {B N : ℕ} (hB : N < B) {m : ℕ} (hm : m ≤ N)
    (X Y : Fin m → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y) (hf : ∀ i, Y i ≤ X i) :
    ∀ᶠ T in Filter.atTop, 0 < (-1 : ℝ) ^ negLexExp X Y *
      (board (fun j => (hT ν B j).eval T) X Y).det := by
  have hlc := weak_sign_leadingCoeff ν hν hB m hm X Y hX hY hf
  have hp : 0 < (C ((-1 : ℝ) ^ negLexExp X Y) * (board (hT ν B) X Y).det).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact hlc
  filter_upwards [eventually_pos_of_leadingCoeff_pos _ hp] with T hh
  have e : (board (fun j => (hT ν B j).eval T) X Y).det =
      ((board (hT ν B) X Y).det).eval T := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    rfl
  rw [e]
  simpa using hh

/-- One real generator function realizes the sign `(-1)^η` of a finite family of feasible pairs
together. -/
theorem exists_hr (F : Finset (Finset ℤ × Finset ℤ)) (hF : ∀ q ∈ F, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ q ∈ F, 0 < (-1 : ℝ) ^ seta q.1 q.2 * sdet hr q.1 q.2 := by
  classical
  set N := F.sup (fun q => q.1.card) with hN
  have hev : ∀ q ∈ F, ∀ᶠ T in Filter.atTop, 0 < (-1 : ℝ) ^ seta q.1 q.2 *
      sdet (fun j => (hT 1 (N + 2) j).eval T) q.1 q.2 := by
    intro q hq
    obtain ⟨hc, -⟩ := hF q hq
    have hle : q.1.card ≤ N := Finset.le_sup (f := fun q : Finset ℤ × Finset ℤ => q.1.card) hq
    have hfe := feas_le (R := q.1) (C := q.2) rfl hc (hF q hq).2
    filter_upwards [weak_sign_eventually 1 one_pos (B := N + 2) (N := N) (by omega) hle
      (desc q.1 rfl) (desc q.2 hc) (desc_strictAnti rfl) (desc_strictAnti hc) hfe] with T hh
    rw [sdet_eq _ rfl hc, seta_eq rfl hc]
    exact hh
  have hall := (Filter.eventually_all_finset F).mpr hev
  obtain ⟨T, hTT⟩ := hall.exists
  exact ⟨fun j => (Contacts.hT 1 (N + 2) j).eval T, fun k hk => by simp [hT_neg 1 (N + 2) hk], hTT⟩

end Contacts

end SkewRibbonPeriod
