-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Extension.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.ExtCount
import SkewRibbonPeriod.Contacts.Leading.ContactTerms
import SkewRibbonPeriod.Contacts.Extension

/-!
# The column-extension lemma, unconditionally

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `lem:column-extension`, `eq:extension-domain`,
`eq:extension-inclusion`).

Let `E`, `F` share the zero-free core `(X, Y)` with the contact `(m, t)`, and let `t < v ≤ m` with
`v` a column of neither diagram.  `R_ext` annihilates every row of `E` on its columns together
with `v`, normalized at the column `0`; `L_F^t` is the column-`t` contact vector of `F`, normalized
at the row `m`.  Adding a row `ρ₀` whose equation is not imposed makes `R_ext` the contact vector of
a label system with `τ = 0`, so its residual at a row only `F` carries has order `ν⁰`, and `L_F^t`
has order `ν⁻¹` at such a row.  The products of the forcing coefficients share one sign, and
`ExtensionSetup` applies.

**Differs from the paper's route.**  The paper compares `R_ext` with the row-`v` contact vector
and treats the restored `v` as a perturbation of order `ν⁻²`; here `R_ext` is solved directly as
the contact vector of the system with the fresh row, in both cases for `v`, and the sign of the
products comes from the two anchor determinants separately.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {m t v : ℤ}

theorem column_extension (S : ExtStanding X Y ZE ZF m t v)
    (hdom : ∀ z ∈ ZF \ ZE, t < z ∧ z < v) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ Rext Lt : ℤ → HahnSeries ℤ ℝ,
        (∀ j, j ∉ insert v (Y ∪ ZE) → Rext j = 0) →
        (∀ i ∈ X ∪ ZE, rightImage (hSeries hr) (insert v (Y ∪ ZE)) Rext i = 0) →
        Rext 0 = 1 →
        (∀ i, i ∉ X ∪ ZF → Lt i = 0) →
        (∀ j ∈ Y ∪ ZF, j ≠ t → leftImage (hSeries hr) (X ∪ ZF) Lt j = 0) →
        Lt m = 1 →
        (pairing (hSeries hr) ((X ∪ ZE) ∪ (X ∪ ZF)) (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Lt Rext = 0
          ↔ ZF ⊆ ZE) := by
  classical
  have hS := S.S
  have hm := S.m_mem
  have h0 := S.zero_mem'
  have ht0 := hS.t0
  have htv := S.tv
  have hvm := S.vm
  have hv0 : v ≠ 0 := by omega
  obtain ⟨ρ0, hρ0⟩ := Infinite.exists_notMem_finset (X ∪ Y ∪ ZE ∪ ZF ∪ {v})
  simp only [mem_union, mem_singleton, not_or] at hρ0
  obtain ⟨⟨⟨⟨hρX, hρY⟩, hρE⟩, hρF⟩, hρv⟩ := hρ0
  obtain ⟨a0, ha0⟩ := Infinite.exists_notMem_finset (X ∪ Y ∪ ZE ∪ ZF ∪ {v, ρ0})
  simp only [mem_union, mem_insert, mem_singleton, not_or] at ha0
  obtain ⟨⟨⟨⟨ha0X, ha0Y⟩, ha0E⟩, ha0F⟩, ha0v, ha0ρ⟩ := ha0
  set Zs : Finset ℤ := ZF \ ZE with hZs
  have hzF : ∀ z ∈ Zs, z ∈ ZF ∧ z ∉ ZE := fun z hz => mem_sdiff.mp hz
  have hzX : ∀ z ∈ Zs, z ∉ X := fun z hz => hS.ZF_not_X (hzF z hz).1
  have hzY : ∀ z ∈ Zs, z ∉ Y := fun z hz => hS.ZF_not_Y (hzF z hz).1
  have hzm : ∀ z ∈ Zs, z < m := fun z hz => by have := (hdom z hz).2; omega
  have hz0 : ∀ z ∈ Zs, 0 ≤ z := fun z hz => by have := (hdom z hz).1; omega
  have hzC2 : ∀ z ∈ Zs, z ∉ C0s Y ZE m t := fun z hz =>
    (hS.offcontact z (mem_union_left _ hz) (hdom z hz).1.ne' (hzm z hz).ne).2
  have hzI1 : ∀ z ∈ Zs, z ∉ X.erase v := fun z hz h => hzX z hz (mem_of_mem_erase h)
  -- the two families of boards
  set I1 : Finset ℤ := X.erase v with hI1
  set C1 : Finset ℤ := extC X Y v with hC1
  set I2 : Finset ℤ := I0s X ZE m t with hI2
  set C2 : Finset ℤ := C0s Y ZE m t with hC2
  set fam : Finset (Finset ℤ × Finset ℤ) := insert (I1, C1) (insert (I2, C2)
    ((Zs.image fun z => numA I1 C1 0 z) ∪ (Zs.image fun z => numG I2 C2 m z))) with hfam
  have hfA : ∀ z ∈ Zs, Feas (numA I1 C1 0 z).1 (numA I1 C1 0 z).2 := fun z hz =>
    S.feas_numA1 (hz0 z hz) (hdom z hz).2 (hzI1 z hz)
  have hfG : ∀ z ∈ Zs, Feas (numG I2 C2 m z).1 (numG I2 C2 m z).2 := fun z hz =>
    hS.feas_numG' (hzm z hz).le (hzC2 z hz)
  have hF : ∀ q ∈ fam, Feas q.1 q.2 := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact S.feas_D1
    · rcases mem_insert.mp hq with rfl | hq
      · exact hS.feas_D
      · rcases mem_union.mp hq with hq | hq
        · obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
          exact hfA z hz
        · obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
          exact hfG z hz
  obtain ⟨hr, hneg, hpos⟩ := exists_hr fam hF
  have hmemA : ∀ z ∈ Zs, numA I1 C1 0 z ∈ fam := fun z hz =>
    mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hz)))
  have hmemG : ∀ z ∈ Zs, numG I2 C2 m z ∈ fam := fun z hz =>
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hz)))
  set d1 := sdet hr I1 C1 with hd1
  set d2 := sdet hr I2 C2 with hd2
  have hd1p : 0 < (-1 : ℝ) ^ seta I1 C1 * d1 := hpos (I1, C1) (mem_insert_self _ _)
  have hd2p : 0 < (-1 : ℝ) ^ seta I2 C2 * d2 :=
    hpos (I2, C2) (mem_insert_of_mem (mem_insert_self _ _))
  have hd1ne : d1 ≠ 0 := by intro h; rw [h] at hd1p; simp at hd1p
  have hd2ne : d2 ≠ 0 := by intro h; rw [h] at hd2p; simp at hd2p
  set a : ℤ → ℝ := fun z => (-1) ^ pA I1 C1 0 z *
    sdet hr (numA I1 C1 0 z).1 (numA I1 C1 0 z).2 / d1 with ha
  set g : ℤ → ℝ := fun z => (-1) ^ pG I2 C2 m z *
    sdet hr (numG I2 C2 m z).1 (numG I2 C2 m z).2 / d2 with hg
  obtain ⟨σ, hσ, hsg⟩ := sign_two S.zero_notin_C1 hS.r_notin_I0s Zs
    (fun z hz => ⟨by have := hz0 z hz; have := (hdom z hz).1; omega, hzm z hz, hzI1 z hz,
      hzC2 z hz⟩)
    ⟨(if v ∈ X then 1 else 0) + Y.card, fun z hz =>
      S.ext_count (hdom z hz).1 (hdom z hz).2 (hzY z hz)⟩ hr d1 d2 a g hfA hfG hd1p hd2p
    (fun z hz => div_mul_cancel₀ _ hd1ne) (fun z hz => div_mul_cancel₀ _ hd2ne)
    (fun z hz => hpos _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ hz)))))
    (fun z hz => hpos _ (hmemG z hz))
  refine ⟨hr, hneg, fun Rext Lt hRs hRr hR0 hLs hLc hLm => ?_⟩
  have dEX : Disjoint ZE X := Finset.disjoint_of_subset_right subset_union_left hS.dE
  have dEY : Disjoint ZE Y := Finset.disjoint_of_subset_right subset_union_right hS.dE
  -- the extension vector as the contact vector of a label system with a fresh omitted row
  have rows1 := ext_rows hS.dXY dEX dEY h0 S.hvY S.hvE hv0 hρX hρY hρE hρv
  have cols1 := ext_cols hS.dXY dEX dEY h0 S.hvY S.hvE hv0 hρX hρY hρE hρv
  have hA1 : (anchorRows (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE)) ρ0 0).card = I1.card := by
    rw [rows1]
  have hB1 : (anchorCols (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE)) ρ0 0).card = I1.card := by
    rw [cols1]; exact S.card_I1_C1
  have det1 : (anchorFin (fun a b => hr (a - b)) (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE)) ρ0 0
      hA1 hB1).det = d1 := anchorFin_det_eq (hr := hr) (hA := hA1) (hB := hB1) rows1 cols1
  have hD1 := anchorDinv_mul (fun a b => hr (a - b)) (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE))
    ρ0 0 hA1 hB1 (by rw [det1]; exact hd1ne)
  have hA1id : ∀ z ∈ Zs, labelForcing (fun a b => hr (a - b)) (insert ρ0 (X ∪ ZE))
      (insert v (Y ∪ ZE)) ρ0 0 (anchorDinv (fun a b => hr (a - b)) (insert ρ0 (X ∪ ZE))
        (insert v (Y ∪ ZE)) ρ0 0 hA1 hB1) z = a z := by
    intro z hz
    have h1 := forcing_mul_det' (hr := hr) (hA := hA1) (hB := hB1) rows1 cols1
      (by rw [det1]; exact hd1ne) (hzI1 z hz)
    rw [det1] at h1
    simp only [ha]
    rw [eq_div_iff hd1ne]
    exact h1
  have hx1 : ∀ b ∈ insert ρ0 (X ∪ ZE), b ≠ ρ0 →
      ∑ c ∈ insert v (Y ∪ ZE), ent (fun a b => hr (a - b)) b c * Rext c = 0 := by
    intro b hb hne
    have hbE : b ∈ X ∪ ZE := by
      rcases mem_insert.mp hb with h | h
      · exact absurd h hne
      · exact h
    have := hRr b hbE
    unfold rightImage at this
    rw [← this]
    exact sum_congr rfl fun c _ => by rw [hSeries_ent]
  have hpad : ∀ z, rightImage (hSeries hr) (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext z =
      ∑ c ∈ insert v (Y ∪ ZE), ent (fun a b => hr (a - b)) z c * Rext c := by
    intro z
    have : rightImage (hSeries hr) (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext z =
        rightImage (hSeries hr) (insert v (Y ∪ ZE)) Rext z := by
      unfold rightImage
      symm
      refine Finset.sum_subset (insert_subset_insert _ Finset.subset_union_left) fun j _ hj => ?_
      rw [hRs j hj, mul_zero]
    rw [this]
    unfold rightImage
    exact sum_congr rfl fun c _ => by rw [hSeries_ent]
  have hε1 : labelEps (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE)) ρ0 0 = 0 := by
    have : (0 : ℤ) ∉ anchorRows (insert ρ0 (X ∪ ZE)) (insert v (Y ∪ ZE)) ρ0 0 := by
      rw [rows1]; exact fun h => S.zero_notin_X (mem_of_mem_erase h)
    simp [labelEps, this]
  have hz_cl1 : ∀ z ∈ Zs, z ∉ insert v (Y ∪ ZE) := by
    intro z hz h
    rcases mem_insert.mp h with e | h
    · have := (hdom z hz).2; omega
    · rcases mem_union.mp h with h | h
      · exact hzY z hz h
      · exact (hzF z hz).2 h
  have abs_w : ∀ z ∈ Zs, HasLead (rightImage (hSeries hr) (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext z)
      0 (a z) := by
    intro z hz
    have := (label_leading (fun a b => hr (a - b)) (mem_insert_self ρ0 _)
      (show (0 : ℤ) ∈ insert v (Y ∪ ZE) from mem_insert_of_mem (mem_union_left _ h0)) Rext hR0 hx1
      _ hD1 z (hz_cl1 z hz)).2 (by rw [hA1id z hz]; exact (hsg z hz).2.1)
    rw [hε1, hA1id z hz] at this
    rw [hpad z]
    exact this
  -- the left vector as the contact vector of the contact system of `F` at `(m, t)`
  have hmY : m ∉ Y := fun h => Finset.disjoint_left.mp hS.dXY hm h
  have hA2 : (anchorRows (Y ∪ ZF) (X ∪ ZF) t m).card = I2.card := by
    rw [hS.rowsF]; exact hS.card_diff_D
  have hB2 : (anchorCols (Y ∪ ZF) (X ∪ ZF) t m).card = I2.card := by rw [hS.colsF]
  have det2 : (anchorFin (fun a b => hr (b - a)) (Y ∪ ZF) (X ∪ ZF) t m hA2 hB2).det = d2 :=
    anchorFin_det_eq_T (hr := hr) (hA := hA2) (hB := hB2) hS.colsF hS.rowsF
  have hD2 := anchorDinv_mul (fun a b => hr (b - a)) (Y ∪ ZF) (X ∪ ZF) t m hA2 hB2
    (by rw [det2]; exact hd2ne)
  have hG2id : ∀ z ∈ Zs, labelForcing (fun a b => hr (b - a)) (Y ∪ ZF) (X ∪ ZF) t m
      (anchorDinv (fun a b => hr (b - a)) (Y ∪ ZF) (X ∪ ZF) t m hA2 hB2) z = g z := by
    intro z hz
    have h1 := forcing_mul_det_T' (hr := hr) (hA := hA2) (hB := hB2) hS.colsF hS.rowsF
      (by rw [det2]; exact hd2ne) (hzC2 z hz)
    rw [det2] at h1
    simp only [hg]
    rw [eq_div_iff hd2ne]
    exact h1
  have hx2 : ∀ b ∈ Y ∪ ZF, b ≠ t →
      ∑ c ∈ X ∪ ZF, ent (fun a b => hr (b - a)) b c * Lt c = 0 := by
    intro b hb hne
    have := hLc b hb hne
    unfold leftImage at this
    rw [← this]
    exact sum_congr rfl fun c _ => by rw [hSeries_ent', mul_comm]
  have hε2 : labelEps (Y ∪ ZF) (X ∪ ZF) t m = 0 := by
    have : (m : ℤ) ∉ anchorRows (Y ∪ ZF) (X ∪ ZF) t m := by
      rw [hS.rowsF]
      unfold C0s
      have hmE : m ∉ ZE := fun h => hS.ZE_not_X h hm
      simp [hmE, mem_erase, hmY]
    simp [labelEps, this]
  have abs_L : ∀ z ∈ Zs, HasLead (Lt z) (-1) (-g z) := by
    intro z hz
    have hnon : z ∈ nonanchor (Y ∪ ZF) (X ∪ ZF) t m := by
      rw [mem_nonanchor]
      exact ⟨mem_union_right _ (hzF z hz).1, mem_union_right _ (hzF z hz).1,
        (hdom z hz).1.ne', (hzm z hz).ne⟩
    have := (label_leading (fun a b => hr (b - a)) (hS.tmemF) (mem_union_left _ hm) Lt hLm hx2
      _ hD2 a0 (by simp [ha0X, ha0F])).1 z hnon (by rw [hG2id z hz]; exact (hsg z hz).2.2)
    rw [hε2, hG2id z hz] at this
    simpa using this
  have hset : ExtensionSetup (hSeries hr) X Y ZE ZF t v m Rext Lt a (fun z => -g z) 0 (-1) :=
    { disjF := hS.dF
      disjE := hS.dE
      tv := S.tv
      vm := S.vm
      domain := hdom
      Rext_supp := hRs
      Rext_rows := hRr
      Lt_supp := hLs
      abs_L := fun z hz => abs_L z hz
      abs_w := fun z hz => abs_w z hz
      sign := by
        rcases hσ with rfl | rfl
        · right
          intro z hz
          have := (hsg z hz).1
          linarith
        · left
          intro z hz
          have := (hsg z hz).1
          linarith }
  exact hset.contraction_eq_zero_iff

end Contacts

end SkewRibbonPeriod
