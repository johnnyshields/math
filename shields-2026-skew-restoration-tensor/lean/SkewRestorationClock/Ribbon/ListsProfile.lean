/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ListsProfile.lean (border matching and window readout)
import SkewGluing.Irreducibility

/-!
# Strictly decreasing lists with connected interlacing are profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "A positive component with first column `a` and last row `b` is a whole
connected diagram of span `b - a`", and "Connected whole functions are irreducible".

Two strictly decreasing integer lists `ξ`, `ζ` of the same length `n + 1` with `ζ_j ≤ ξ_{j+1}` for
all `j < n` (the weak height stays positive between the entries) and `ζ_n < ξ_n` are the beta lists
of a profile up to a common translation (`exists_profile_of_lists`).  The determinant of
`(h_{ξ_i - ζ_j})` is then `Profile.schur` of that profile, hence irreducible
(`irreducible_det_jtMatrix`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing

/-- Lists with connected interlacing come from a profile, up to translation. -/
theorem exists_profile_of_lists {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hint : ∀ j : Fin n, ζ j.castSucc ≤ ξ j.succ)
    (hpos : ζ (Fin.last n) < ξ (Fin.last n)) :
    ∃ P : Profile n, ∀ i j, P.xi i - P.zeta j = ξ i - ζ j := by
  have hr : ∀ i : Fin (n + 1), 0 < ξ i - ζ i := by
    intro i
    by_cases h : i = Fin.last n
    · subst h; omega
    · have h1 : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun e => h (Fin.ext e))
      have := hint ⟨i.val, h1⟩
      have h2 := hξ (show i < (⟨i.val, h1⟩ : Fin n).succ from by simp [Fin.lt_def])
      have e : (⟨i.val, h1⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [e] at this
      omega
  have hs : ∀ j : Fin n, ξ j.succ < ξ j.castSucc := fun j => hξ (Fin.castSucc_lt_succ)
  have hz : ∀ j : Fin n, ζ j.succ < ζ j.castSucc := fun j => hζ (Fin.castSucc_lt_succ)
  let P : Profile n :=
    { r := fun i => (ξ i - ζ i).toNat
      g := fun j => (ξ j.succ - ζ j.castSucc).toNat
      r_pos := fun i => by have := hr i; omega
      g_lt_castSucc := fun j => by have := hs j; have := hr j.castSucc; have := hint j; omega
      g_lt_succ := fun j => by have := hz j; have := hr j.succ; have := hint j; omega }
  have hzeta : ∀ j : Fin (n + 1), P.zeta j = ζ j - ζ (Fin.last n) := by
    intro j
    induction j using Fin.reverseInduction with
    | last => rw [P.zeta_last]; ring
    | cast j ih =>
      rw [P.zeta_castSucc, ih]
      have := hr j.succ; have := hint j
      change _ + ((ξ j.succ - ζ j.succ).toNat : ℤ) - ((ξ j.succ - ζ j.castSucc).toNat : ℤ) = _
      omega
  refine ⟨P, fun i j => ?_⟩
  have hx : P.xi i = ξ i - ζ (Fin.last n) := by
    unfold Profile.xi
    rw [hzeta i]
    change _ + ((ξ i - ζ i).toNat : ℤ) = _
    have := hr i
    omega
  rw [hx, hzeta j]
  ring

/-- The determinant of the Jacobi--Trudi matrix of such lists is the Schur function of a profile. -/
theorem exists_profile_det_jtMatrix {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hint : ∀ j : Fin n, ζ j.castSucc ≤ ξ j.succ)
    (hpos : ζ (Fin.last n) < ξ (Fin.last n)) :
    ∃ P : Profile n, (jtMatrix ξ ζ).det = P.schur := by
  obtain ⟨P, hP⟩ := exists_profile_of_lists ξ ζ hξ hζ hint hpos
  refine ⟨P, ?_⟩
  rw [schur_eq_det_jtMatrix]
  congr 1
  ext i j
  simp only [jtMatrix, Matrix.of_apply, hP]

/-- **The determinant of a connected block is irreducible** (`Barekat`). -/
theorem irreducible_det_jtMatrix {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hint : ∀ j : Fin n, ζ j.castSucc ≤ ξ j.succ)
    (hpos : ζ (Fin.last n) < ξ (Fin.last n)) : Irreducible (jtMatrix ξ ζ).det := by
  obtain ⟨P, hP⟩ := exists_profile_det_jtMatrix ξ ζ hξ hζ hint hpos
  rw [hP]
  exact irreducible_schur n P

/-- **A connected block in increasing order.**  Let `r`, `c` be the rows and columns of a block
in increasing order, paired by position, with the `t`-th column at or before the `(t-1)`-st row
(the weak height is positive inside) and the first column before the first row.  The determinant of
`(h_{r_i - c_j})` is irreducible. -/
theorem irreducible_det_of_increasing {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hint : ∀ t : Fin n, c t.succ ≤ r t.castSucc) (hpos : c 0 < r 0) :
    Irreducible
      (Matrix.of fun i j => hh (r i - c j) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda).det := by
  have h := irreducible_det_jtMatrix (n := n) (fun i => r i.rev) (fun i => c i.rev)
    (fun i j hij => hr (Fin.rev_lt_rev.mpr hij)) (fun i j hij => hc (Fin.rev_lt_rev.mpr hij))
    (fun j => by
      have := hint j.rev
      simpa [Fin.rev_castSucc, Fin.rev_succ] using this)
    (by simpa using hpos)
  have e : (jtMatrix (fun i : Fin (n + 1) => r i.rev) fun i => c i.rev) =
      (Matrix.of fun i j => hh (r i - c j) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda).submatrix
        Fin.revPerm Fin.revPerm := by
    ext i j; rfl
  rw [e, Matrix.det_submatrix_equiv_self] at h
  exact h

end SkewRestorationClock.Ribbon
