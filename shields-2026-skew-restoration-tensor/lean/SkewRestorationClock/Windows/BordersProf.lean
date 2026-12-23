/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersProf.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersFlags
import SkewRestorationClock.Operators.Diagram

/-!
# The proper board of a profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the proper board of a connected diagram, the flags of its proper rows `ξ_{i+1}` and
columns `ζ_i`.

For a profile `P`, `profRows P` and `profCols P` are these position sets.  `occFlags_of_profile`
gives `OccFlags` from positive components of the flag pair, and `bd_profRows` identifies the sorted
minor of the proper board with the determinant of the Jacobi--Trudi matrix of the decreasing lists.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators Finset

variable {n : ℕ} (P : Profile n)

/-- The rows of the proper board `ξ_{i+1}`, as positions. -/
def profRows : Finset ℕ := Finset.univ.image fun j : Fin n => (P.xi j.succ).toNat

/-- The columns of the proper board `ζ_i`, as positions. -/
def profCols : Finset ℕ := Finset.univ.image fun j : Fin n => (P.zeta j.castSucc).toNat

theorem profRows_card : (profRows P).card = n := by
  unfold profRows
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  have h1 := P.xi_pos i.succ
  have h2 := P.xi_pos j.succ
  simp only at h
  exact Fin.succ_injective _ (P.xi_strictAnti.injective (by omega))

theorem profCols_card : (profCols P).card = n := by
  unfold profCols
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  have h1 := P.zeta_nonneg i.castSucc
  have h2 := P.zeta_nonneg j.castSucc
  simp only at h
  exact Fin.castSucc_injective _ (P.zeta_strictAnti.injective (by omega))

theorem rows_lt_span {x : ℕ} (hx : x ∈ profRows P) : x < Prof.span P := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
  have h1 : P.xi j.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos j)
  have h2 := P.xi_pos j.succ
  unfold Prof.span
  omega

theorem cols_pos {x : ℕ} (hx : x ∈ profCols P) : 0 < x := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
  have h1 : P.zeta (Fin.last n) < P.zeta j.castSucc := P.zeta_strictAnti (Fin.castSucc_lt_last j)
  rw [P.zeta_last] at h1
  omega

theorem cols_lt_span {x : ℕ} (hx : x ∈ profCols P) : x < Prof.span P := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
  have h1 : P.xi j.castSucc ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le _)
  have h2 := P.xi_sub_zeta j.castSucc
  have h3 := P.r_pos j.castSucc
  have h4 := P.zeta_nonneg j.castSucc
  unfold Prof.span
  omega

/-- **`OccFlags` from positive components of the proper flags of a profile.** -/
theorem occFlags_of_profile {r : ℕ} {a e : ℕ → ℕ}
    (hcomp : ∀ i, i < r → Ribbon.IsPosComp (profRows P, profCols P) (a (i + 1)) (e i))
    (ha : ∀ i, i + 1 < r → a (i + 1) < a (i + 2)) (ha0 : a 0 = 0) (he : e r = Prof.span P) :
    OccFlags (profRows P) (profCols P) (Prof.span P) r a e where
  N_pos := by have := P.xi_pos 0; unfold Prof.span; omega
  rows_lt := fun x hx => rows_lt_span P hx
  cols_pos := fun x hx => cols_pos P hx
  cols_lt := fun x hx => cols_lt_span P hx
  card := by rw [profRows_card, profCols_card]
  comp := hcomp
  a_inc := ha
  a_zero := ha0
  e_last := he

/-- **The sorted minor of decreasing nonnegative lists is the Jacobi--Trudi determinant.** -/
theorem bd_of_decreasing {k : ℕ} (ξ ζ : Fin k → ℤ) (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (h1 : ∀ i, 0 ≤ ξ i) (h2 : ∀ i, 0 ≤ ζ i) :
    bd toep (Finset.univ.image fun i => (ξ i).toNat) (Finset.univ.image fun i => (ζ i).toNat) =
      (jtMatrix ξ ζ).det := by
  have hr : StrictMono fun i : Fin k => (ξ i.rev).toNat := fun i j hij => by
    have := hξ (Fin.rev_lt_rev.2 hij)
    have := h1 i.rev
    have := h1 j.rev
    simp only
    omega
  have hc : StrictMono fun i : Fin k => (ζ i.rev).toNat := fun i j hij => by
    have := hζ (Fin.rev_lt_rev.2 hij)
    have := h2 i.rev
    have := h2 j.rev
    simp only
    omega
  have himg : ∀ g : Fin k → ℤ, (Finset.univ.image fun i : Fin k => (g i.rev).toNat) =
      Finset.univ.image fun i => (g i).toNat := fun g => by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.rev, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.rev, by simp⟩
  rw [← himg ξ, ← himg ζ, bd_of_enum toep _ _ hr hc]
  rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := k))]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, Matrix.submatrix_apply, jtMatrix, Fin.revPerm_apply, toep,
    Fin.rev_rev]
  have := h1 i
  have := h2 j
  congr 1
  omega

/-- The sorted minor of the proper board is the proper Jacobi--Trudi determinant. -/
theorem bd_profile_proper :
    bd toep (profRows P) (profCols P) =
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det :=
  bd_of_decreasing _ _ (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) (fun _ => (P.xi_pos _).le)
    (fun _ => P.zeta_nonneg _)

/-- The sorted minor of the full board is the Schur function of the profile. -/
theorem bd_profile_full :
    bd toep (Finset.univ.image fun i : Fin (n + 1) => (P.xi i).toNat)
      (Finset.univ.image fun i : Fin (n + 1) => (P.zeta i).toNat) = P.schur := by
  rw [schur_eq_det_jtMatrix]
  exact bd_of_decreasing _ _ P.xi_strictAnti P.zeta_strictAnti (fun _ => (P.xi_pos _).le)
    P.zeta_nonneg

theorem profRows_full : (Finset.univ.image fun i : Fin (n + 1) => (P.xi i).toNat) =
    insert (Prof.span P) (profRows P) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, profRows]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · left; rfl
    · right; exact ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

theorem profCols_full : (Finset.univ.image fun i : Fin (n + 1) => (P.zeta i).toNat) =
    insert 0 (profCols P) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, profCols]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · left; simp [P.zeta_last]
    · right; exact ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last n, by simp [P.zeta_last]⟩
    · exact ⟨j.castSucc, rfl⟩

/-- **The full minor of a proper board with occurrences.** -/
theorem OccFlags.full_eq {Pr Pc : Finset ℕ} {N r : ℕ} {a e : ℕ → ℕ}
    (D : OccFlags Pr Pc N r a e) :
    (OccFlags.Qr Pr r e ∪ (range (r + 1)).image e) =
        insert N Pr ∧
      (OccFlags.Qc Pc r a ∪ (range (r + 1)).image a) = insert 0 Pc := by
  constructor
  · have h := D.rowsB_eq
    unfold rowsB at h
    rw [range_add_one, Finset.image_insert, D.e_last, Finset.union_insert, h]
  · have h := D.colsB_eq
    unfold colsB at h
    have : (OccFlags.Qc Pc r a ∪ (range (r + 1)).image a) =
        insert (a 0) (OccFlags.Qc Pc r a ∪ (range r).image fun j => a (j + 1)) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro (h | ⟨i, ⟨_, hi⟩, rfl⟩)
        · exact Or.inr (Or.inl h)
        · rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩,
              by simp [Nat.sub_add_cancel hi0]⟩)
      · rintro (rfl | h | ⟨i, ⟨_, hi⟩, rfl⟩)
        · exact Or.inr ⟨0, ⟨le_rfl, by omega⟩, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨i + 1, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    rw [this, D.a_zero, h]

/-- **The `MateData` of a profile**: the occurrences of `f` as positive components of the proper
flags, with the full minor the Schur function and the proper minor the proper Jacobi--Trudi
determinant. -/
theorem mateData_profile {f : Lambda} {s r : ℕ} {a e : ℕ → ℕ}
    (D : OccFlags (profRows P) (profCols P) (Prof.span P) r a e) (hr : 0 < r)
    (he : ∀ i, i < r → e i = a (i + 1) + s)
    (hocc : ∀ i, i < r → bd toep (window (profRows P) (a (i + 1)) (e i + 1))
      (window (profCols P) (a (i + 1)) (e i + 1)) ∈ Ideal.span {f})
    (hq : bd toep (OccFlags.Qr (profRows P) r e) (OccFlags.Qc (profCols P) r a) ∉
      Ideal.span {f})
    (hin : ∀ i, i ≤ r → innerMinor toep (OccFlags.Qr (profRows P) r e)
      (OccFlags.Qc (profCols P) r a) a e i ∉ Ideal.span {f}) :
    (D.mateData hr he hocc hq hin).fullMinor = P.schur ∧
      (D.mateData hr he hocc hq hin).properMinor =
        (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  refine ⟨?_, ?_⟩
  · change bd toep (OccFlags.Qr (profRows P) r e ∪ (range (r + 1)).image e)
      (OccFlags.Qc (profCols P) r a ∪ (range (r + 1)).image a) = P.schur
    rw [D.full_eq.1, D.full_eq.2, ← profRows_full, ← profCols_full, bd_profile_full]
  · rw [D.properMinor_mateData hr he hocc hq hin, bd_profile_proper]

end SkewRestorationClock.Windows
