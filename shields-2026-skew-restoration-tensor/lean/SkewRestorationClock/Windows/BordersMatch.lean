/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersMatch.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersProf

/-!
# The matching of the borders of two profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): the multiset of reduced border monics of a mate and of its source is
the same, and the mate opens on the pitch grid.

`profiles_match`: two profiles with equal Schur function and equal proper determinant, and the
occurrences of the prime `f` (positive components of the proper flags with determinant exactly `±f`)
in each, have matched borders (`Multiset.Rel`: same top letter, same reduced monic modulo `f`).
`profiles_grid`: if the spans of the borders of the first are congruent to `w` modulo `p`, every
opening of the second is a multiple of `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators Finset MvPolynomial

/-- The inputs of the border calculation for one profile. -/
structure ProfileOcc {n : ℕ} (P : Profile n) (f : Lambda) (s : ℕ) where
  r : ℕ
  a : ℕ → ℕ
  e : ℕ → ℕ
  flags : OccFlags (profRows P) (profCols P) (Prof.span P) r a e
  r_pos : 0 < r
  e_eq : ∀ i, i < r → e i = a (i + 1) + s
  occ_eq : ∀ i, i < r → ∃ ε : ℤˣ, bd toep (window (profRows P) (a (i + 1)) (e i + 1))
    (window (profCols P) (a (i + 1)) (e i + 1)) = ((ε : ℤ) : Lambda) * f
  q_ne : bd toep (OccFlags.Qr (profRows P) r e) (OccFlags.Qc (profCols P) r a) ∉ Ideal.span {f}
  inner_ne : ∀ i, i ≤ r → innerMinor toep (OccFlags.Qr (profRows P) r e)
    (OccFlags.Qc (profCols P) r a) a e i ∉ Ideal.span {f}

namespace ProfileOcc

variable {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)

/-- The `MateData` of a profile with occurrences. -/
noncomputable def mate : MateData f s :=
  O.flags.mateData O.r_pos O.e_eq
    (fun i hi => by
      have h := (O.occ_eq i hi).choose_spec
      rw [h]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)) O.q_ne O.inner_ne

theorem mate_full : O.mate.fullMinor = P.schur :=
  (mateData_profile P O.flags O.r_pos O.e_eq _ O.q_ne O.inner_ne).1

theorem mate_proper : O.mate.properMinor =
    (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det :=
  (mateData_profile P O.flags O.r_pos O.e_eq _ O.q_ne O.inner_ne).2

theorem mate_occ_eq {i : ℕ} (hi : i < O.r) : ∃ ε : ℤˣ,
    occMinor O.mate.Qr O.mate.Qc O.mate.a O.mate.e i = ((ε : ℤ) : Lambda) * f := by
  obtain ⟨ε, h⟩ := O.occ_eq i hi
  refine ⟨ε, ?_⟩
  unfold occMinor
  change bd toep (window (insert (O.e i) (OccFlags.Qr (profRows P) O.r O.e)) (O.a (i + 1))
      (O.e i + 1)) (window (insert (O.a (i + 1)) (OccFlags.Qc (profCols P) O.r O.a)) (O.a (i + 1))
      (O.e i + 1)) = _
  rw [O.flags.window_rows hi, O.flags.window_cols hi]
  exact h

end ProfileOcc

variable {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}

/-- **Matched borders of two profiles.** -/
theorem profiles_match (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) :
    O₁.r = O₂.r ∧ Multiset.Rel (Border.Related f) O₁.mate.borders O₂.mate.borders := by
  have hP' : O₁.mate.properMinor = O₂.mate.properMinor := by
    rw [O₁.mate_proper, O₂.mate_proper]; exact hP
  obtain ⟨hr, u, hu⟩ := mates_q_eq hf hs O₁.mate O₂.mate hd
    (fun k hk => O₁.mate_occ_eq hk) (fun k hk => O₂.mate_occ_eq hk) hP'
  refine ⟨hr, mates_match hf hfs O₁.mate O₂.mate ?_ ?_ ⟨u, ?_⟩⟩
  · rw [O₁.mate_full]; exact hMne
  · rw [O₁.mate_full, O₂.mate_full]; exact hM
  · rw [hu, sub_self]; exact Ideal.zero_mem _

/-- **The mate opens on the pitch grid.** -/
theorem profiles_grid (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) {p : ℕ} {w : ℤ}
    (hsrc : ∀ j ≤ O₁.r, (p : ℤ) ∣ ((O₁.e j : ℤ) - O₁.a j - w)) (hsw : (p : ℤ) ∣ ((s : ℤ) - w)) :
    ∀ i ≤ O₂.r, (p : ℤ) ∣ (O₂.a i : ℤ) :=
  grid_of_match (D₁ := O₁.mate) (D₂ := O₂.mate)
    (profiles_match hf hfs hs hd O₁ O₂ hM hMne hP).2 hsrc hsw O₂.flags.a_zero

end SkewRestorationClock.Windows
