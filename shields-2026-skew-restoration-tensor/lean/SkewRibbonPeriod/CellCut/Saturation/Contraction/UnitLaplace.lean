-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/UnitLaplace.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/UnitLaplace.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/UnitLaplace.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort

/-!
# Laplace expansion along order-preserving unit rows

Supports `eq:all-unit-contraction` in `shields-2026-skew-ribbon-period.tex`, section "Integral
cuts with a cell-only proper interior" (`app:cell-cut`, `thm:cell-cut`): "the chosen equal-beta
positions preserve their relative order, so their Laplace sign is
`(-1)^(∑ i + ∑ j)`".

If the rows of a square matrix indexed by `Fin n` in a set `S` are the standard unit vectors
`e_{u i}` with `u` strictly increasing on `S`, then the determinant is
`(-1)^(∑_{i ∈ S} (i + u i))` times the determinant of the submatrix on the complementary rows and
the complementary columns, each taken in increasing order.  The proof deletes the last unit row
with one application of Mathlib's expansion along a row, so the signs are the alternating signs of
that expansion and no inversion count is needed.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

variable {R : Type*} [CommRing R]

theorem succAbove_val_of_lt {n : ℕ} (p : Fin (n + 1)) (k : Fin n) (h : p.succAbove k < p) :
    ((p.succAbove k : Fin (n + 1)) : ℕ) = k := by
  unfold Fin.succAbove at h ⊢
  split_ifs at h ⊢ with hc
  · simp
  · exfalso
    have : p ≤ Fin.castSucc k := not_lt.mp hc
    have h2 : Fin.castSucc k < k.succ := Fin.castSucc_lt_succ
    exact absurd (lt_of_le_of_lt this h2) (not_lt.mpr h.le)

/-- A strictly increasing self-map of `Fin d` hitting every point is the identity. -/
theorem strictMono_eq_id {d : ℕ} {f : Fin d → Fin d} (hf : StrictMono f)
    (h : ∀ x, x ∈ Set.range f) : f = id := by
  have h1 := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin d))) (k := d)
    (by simp) (f := f) (fun x => Finset.mem_univ _) hf
  have h2 := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin d))) (k := d)
    (by simp) (f := id) (fun x => Finset.mem_univ _) strictMono_id
  rw [h1, ← h2]

/-- **Laplace expansion along order-preserving unit rows.** -/
theorem det_unit_rows : ∀ (m n : ℕ) (S : Finset (Fin n)), S.card = m → ∀ (u : Fin n → Fin n)
    (N : Matrix (Fin n) (Fin n) R) (d : ℕ) (ιR ιC : Fin d → Fin n),
    StrictMonoOn u (S : Set (Fin n)) →
    (∀ i ∈ S, ∀ j, N i j = if j = u i then 1 else 0) →
    StrictMono ιR → StrictMono ιC →
    (∀ x, x ∈ Set.range ιR ↔ x ∉ S) → (∀ x, x ∈ Set.range ιC ↔ x ∉ S.image u) →
    N.det = (-1) ^ (∑ i ∈ S, ((i : ℕ) + u i)) * (N.submatrix ιR ιC).det := by
  intro m
  induction m with
  | zero =>
    intro n S hS u N d ιR ιC _ _ hR hC hRr hCr
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst hS0
    have hsR : Function.Surjective ιR := fun x => (hRr x).mpr (by simp)
    have hd : d = n := by
      have := Fintype.card_of_bijective ⟨hR.injective, hsR⟩
      simpa using this
    subst hd
    have e1 : ιR = id := strictMono_eq_id hR hsR
    have e2 : ιC = id := strictMono_eq_id hC (fun x => (hCr x).mpr (by simp))
    subst e1 e2
    simp
  | succ m ih =>
    intro n S hS u N d ιR ιC hu hN hR hC hRr hCr
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by
      have := (hne.choose_spec); have := (hne.choose).2; omega⟩
    set i0 := S.max' hne with hi0
    have hi0S : i0 ∈ S := Finset.max'_mem S hne
    set j0 := u i0 with hj0
    have hlt : ∀ i ∈ S, i ≠ i0 → i < i0 := fun i hi hne' =>
      lt_of_le_of_ne (Finset.le_max' S i hi) hne'
    have hujlt : ∀ i ∈ S, i ≠ i0 → u i < j0 := fun i hi hne' => hu hi hi0S (hlt i hi hne')
    -- expansion along the row `i0`
    have hrow : N.det = (-1) ^ ((i0 : ℕ) + j0) * (N.submatrix i0.succAbove j0.succAbove).det := by
      rw [Matrix.det_succ_row N i0, Finset.sum_eq_single j0]
      · rw [hN i0 hi0S j0, if_pos rfl, mul_one]
      · intro j _ hj
        rw [hN i0 hi0S j, if_neg hj]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    classical
    set sa : Fin n' → Fin (n' + 1) := i0.succAbove with hsa
    set sb : Fin n' → Fin (n' + 1) := j0.succAbove with hsb
    have hsaM : StrictMono sa := Fin.strictMono_succAbove i0
    have hsbM : StrictMono sb := Fin.strictMono_succAbove j0
    -- the surviving unit rows and their columns in the minor
    set S' : Finset (Fin n') := Finset.univ.filter (fun k => sa k ∈ S) with hS'
    have hmemS' : ∀ k, k ∈ S' ↔ sa k ∈ S := fun k => by simp [hS']
    have hsane : ∀ k, sa k ≠ i0 := fun k => Fin.succAbove_ne i0 k
    have hexu : ∀ k, ∃ z, sb z = u (sa k) ∨ sa k ∉ S := by
      intro k
      by_cases hk : sa k ∈ S
      · have := hujlt (sa k) hk (hsane k)
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (x := u (sa k)) (y := j0) (ne_of_lt this)
        exact ⟨z, Or.inl hz⟩
      · exact ⟨k, Or.inr hk⟩
    choose u' hu' using hexu
    have hu'eq : ∀ k ∈ S', sb (u' k) = u (sa k) := fun k hk =>
      (hu' k).resolve_right (by rw [hmemS'] at hk; exact not_not.mpr hk)
    have hcardS' : S'.card = m := by
      have h1 : S.erase i0 = S'.image sa := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hx, hxS⟩
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx
          exact ⟨k, (hmemS' k).mpr (by rw [hsa]; rw [hk]; exact hxS), hk⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨hsane k, (hmemS' k).mp hk⟩
      have h2 := congrArg Finset.card h1
      rw [Finset.card_erase_of_mem hi0S, Finset.card_image_of_injective _ hsaM.injective] at h2
      omega
    have hN' : ∀ k ∈ S', ∀ z, (N.submatrix sa sb) k z = if z = u' k then 1 else 0 := by
      intro k hk z
      simp only [Matrix.submatrix_apply]
      rw [hN (sa k) ((hmemS' k).mp hk) (sb z)]
      have : (sb z = u (sa k)) ↔ z = u' k := by
        rw [← hu'eq k hk]; exact hsbM.injective.eq_iff
      simp only [this]
    have hu'M : StrictMonoOn u' (S' : Set (Fin n')) := by
      intro k hk l hl hkl
      have := hu (Finset.mem_coe.mpr ((hmemS' k).mp hk)) (Finset.mem_coe.mpr ((hmemS' l).mp hl))
        (hsaM hkl)
      rw [← hu'eq k hk, ← hu'eq l hl] at this
      exact hsbM.lt_iff_lt.mp this
    have hneR : ∀ a, ιR a ≠ i0 := fun a h =>
      ((hRr (ιR a)).mp ⟨a, rfl⟩) (h ▸ hi0S)
    have hneC : ∀ a, ιC a ≠ j0 := fun a h =>
      ((hCr (ιC a)).mp ⟨a, rfl⟩) (Finset.mem_image.mpr ⟨i0, hi0S, h.symm⟩)
    choose ιR' hιR' using fun a => Fin.exists_succAbove_eq (hneR a)
    choose ιC' hιC' using fun a => Fin.exists_succAbove_eq (hneC a)
    have hιR'M : StrictMono ιR' := fun a b hab => by
      apply hsaM.lt_iff_lt.mp
      show i0.succAbove _ < i0.succAbove _
      rw [hιR', hιR']; exact hR hab
    have hιC'M : StrictMono ιC' := fun a b hab => by
      apply hsbM.lt_iff_lt.mp
      show j0.succAbove _ < j0.succAbove _
      rw [hιC', hιC']; exact hC hab
    have hRr' : ∀ x, x ∈ Set.range ιR' ↔ x ∉ S' := by
      intro x
      constructor
      · rintro ⟨a, rfl⟩ hx
        rw [hmemS'] at hx
        have : sa (ιR' a) = ιR a := hιR' a
        rw [this] at hx
        exact ((hRr (ιR a)).mp ⟨a, rfl⟩) hx
      · intro hx
        have : sa x ∉ S := fun h => hx ((hmemS' x).mpr h)
        obtain ⟨a, ha⟩ := (hRr (sa x)).mpr this
        refine ⟨a, hsaM.injective ?_⟩
        rw [show sa (ιR' a) = ιR a from hιR' a]; exact ha
    have hCr' : ∀ x, x ∈ Set.range ιC' ↔ x ∉ S'.image u' := by
      intro x
      constructor
      · rintro ⟨a, rfl⟩ hx
        obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
        have h1 : sb (ιC' a) = ιC a := hιC' a
        have h2 : sb (u' k) = u (sa k) := hu'eq k hk
        rw [hkx, h1] at h2
        exact ((hCr (ιC a)).mp ⟨a, rfl⟩) (Finset.mem_image.mpr ⟨sa k, (hmemS' k).mp hk, h2.symm⟩)
      · intro hx
        have : sb x ∉ S.image u := by
          intro h
          obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp h
          have hine : i ≠ i0 := by
            rintro rfl
            exact Fin.succAbove_ne j0 x hix.symm
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hine
          have hkS' : k ∈ S' := (hmemS' k).mpr (by rw [hsa]; rw [hk]; exact hi)
          apply hx
          refine Finset.mem_image.mpr ⟨k, hkS', hsbM.injective ?_⟩
          rw [hu'eq k hkS', ← hix]
          congr 1
        obtain ⟨a, ha⟩ := (hCr (sb x)).mpr this
        refine ⟨a, hsbM.injective ?_⟩
        rw [show sb (ιC' a) = ιC a from hιC' a]; exact ha
    have hih := ih n' S' hcardS' u' (N.submatrix sa sb) d ιR' ιC' hu'M hN' hιR'M hιC'M hRr' hCr'
    have hsub : (N.submatrix sa sb).submatrix ιR' ιC' = N.submatrix ιR ιC := by
      ext a b
      simp only [Matrix.submatrix_apply]
      rw [show sa (ιR' a) = ιR a from hιR' a, show sb (ιC' b) = ιC b from hιC' b]
    have hsum : ∑ i ∈ S, (((i : ℕ)) + (u i : ℕ)) =
        ((i0 : ℕ) + j0) + ∑ k ∈ S', (((k : ℕ)) + (u' k : ℕ)) := by
      rw [← Finset.add_sum_erase S _ hi0S]
      congr 1
      have h1 : S.erase i0 = S'.image sa := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hx, hxS⟩
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx
          exact ⟨k, (hmemS' k).mpr (by rw [hsa]; rw [hk]; exact hxS), hk⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨hsane k, (hmemS' k).mp hk⟩
      rw [h1, Finset.sum_image (fun x _ y _ h => hsaM.injective h)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkS : sa k ∈ S := (hmemS' k).mp hk
      have h1 : ((sa k : Fin (n' + 1)) : ℕ) = k :=
        succAbove_val_of_lt i0 k (hlt (sa k) hkS (hsane k))
      have hlt2 : sb (u' k) < j0 := by
        rw [hu'eq k hk]; exact hujlt (sa k) hkS (hsane k)
      have h2 : ((sb (u' k) : Fin (n' + 1)) : ℕ) = u' k := succAbove_val_of_lt j0 (u' k) hlt2
      rw [hu'eq k hk] at h2
      rw [h1, h2]
    rw [hrow, hih, hsub, hsum, pow_add]
    ring

end SkewRibbonPeriod
