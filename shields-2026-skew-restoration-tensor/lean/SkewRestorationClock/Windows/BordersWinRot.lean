/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinRot.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinIsCut

/-!
# The flags of the half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "The cuts before `p` from each end hold in the parent."

The proper flags of the half-turn `P.rotate` are the reflections of those of `P`
(`profRows_rotate`, `profCols_rotate`: rows `m - c`, `c` a column; columns `m - r`, `r` a row).
Hence the balance of the flags of `P.rotate` at `p` is the balance of those of `P` at `m + 1 - p`
(`bal_rotate_of_bal`), and `parentCuts_of_isCut` derives the two balance conditions of `ParentCuts`
from cuts of the proper board of the parent at `p` and at `m + 1 - p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset

section Rot

variable {n : ℕ} (P : Profile n)

theorem profRows_rotate :
    profRows P.rotate = (profCols P).image (fun c => Prof.span P - c) := by
  have hx0 : P.xi 0 = (Prof.span P : ℤ) := by
    have := P.xi_pos 0
    unfold Prof.span
    omega
  ext x
  constructor
  · intro hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    have hmem : (P.zeta j.rev.castSucc).toNat ∈ profCols P :=
      Finset.mem_image.2 ⟨j.rev, Finset.mem_univ _, rfl⟩
    have hlt := cols_lt_span P hmem
    have hnn := P.zeta_nonneg j.rev.castSucc
    refine Finset.mem_image.2 ⟨_, hmem, ?_⟩
    have : j.rev.castSucc = j.succ.rev := by rw [Fin.rev_succ]
    rw [Profile.xi_rotate, hx0, ← this]
    omega
  · intro hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    have hlt := cols_lt_span P hc
    have hnn := P.zeta_nonneg k.castSucc
    refine Finset.mem_image.2 ⟨k.rev, Finset.mem_univ _, ?_⟩
    have : (k.rev.succ).rev = k.castSucc := by rw [Fin.rev_succ, Fin.rev_rev]
    rw [Profile.xi_rotate, hx0, this]
    omega

theorem profCols_rotate :
    profCols P.rotate = (profRows P).image (fun c => Prof.span P - c) := by
  have hx0 : P.xi 0 = (Prof.span P : ℤ) := by
    have := P.xi_pos 0
    unfold Prof.span
    omega
  ext x
  constructor
  · intro hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    have hmem : (P.xi j.rev.succ).toNat ∈ profRows P :=
      Finset.mem_image.2 ⟨j.rev, Finset.mem_univ _, rfl⟩
    have hlt := rows_lt_span P hmem
    have hnn := P.xi_pos j.rev.succ
    refine Finset.mem_image.2 ⟨_, hmem, ?_⟩
    have : (j.castSucc).rev = j.rev.succ := by rw [Fin.rev_castSucc]
    rw [Profile.zeta_rotate, hx0, this]
    omega
  · intro hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    have hlt := rows_lt_span P hc
    have hnn := P.xi_pos k.succ
    refine Finset.mem_image.2 ⟨k.rev, Finset.mem_univ _, ?_⟩
    have : (k.rev.castSucc).rev = k.succ := by rw [Fin.rev_castSucc, Fin.rev_rev]
    rw [Profile.zeta_rotate, hx0, this]
    omega

end Rot

theorem card_reflect_below {S : Finset ℕ} {m p : ℕ} (hS : ∀ x ∈ S, x < m) (hp : p ≤ m) :
    (below (S.image fun c => m - c) p).card = S.card - (below S (m + 1 - p)).card := by
  have h1 : below (S.image fun c => m - c) p = (S.filter fun c => m + 1 - p ≤ c).image
      (fun c => m - c) := by
    ext y
    simp only [below, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, h⟩
      exact ⟨c, ⟨hc, by have := hS c hc; omega⟩, rfl⟩
    · rintro ⟨c, ⟨hc, h⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, by have := hS c hc; omega⟩
  rw [h1, Finset.card_image_of_injOn, below]
  · have := Finset.card_filter_add_card_filter_not (s := S) (fun c => c < m + 1 - p)
    have h2 : (S.filter fun c => ¬ c < m + 1 - p) = S.filter fun c => m + 1 - p ≤ c := by
      ext c; simp
    rw [h2] at this
    omega
  · intro x hx y hy h
    have := hS x (Finset.mem_filter.1 hx).1
    have := hS y (Finset.mem_filter.1 hy).1
    simp only at h
    omega

theorem bal_rotate_of_bal {n : ℕ} (P : Profile n) {p : ℕ} (hp : p ≤ Prof.span P)
    (h : Bal (profRows P) (profCols P) (Prof.span P + 1 - p)) :
    Bal (profRows P.rotate) (profCols P.rotate) p := by
  rw [profRows_rotate, profCols_rotate]
  unfold Bal at h ⊢
  rw [card_reflect_below (fun x hx => rows_lt_span P hx) hp,
    card_reflect_below (fun x hx => cols_lt_span P hx) hp, profRows_card, profCols_card]
  rw [← profCols_card P] at *
  omega

end SkewRestorationClock.Windows
