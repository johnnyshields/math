/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.EmptyCycles
import SkewRibbonRecognition.Endpoints.CellWords

/-!
# Empty cycles at gcd one: the flag form

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, `rt:empty-cycles`), the case `g = 1` in the form
`X_J = r - Y_J` of the complete flags.

For a profile `P` whose cell diagram satisfies the shift conditions of `rt:empty-cycles` with
`gcd r w = 1`, the row beta list `ξ` (the complete row flag `X_J`, top `r` included) is the
reflection `r - ζ` of the column beta list (the complete column flag `Y_J`, zero included):
`empty_cycles_flags` as sets, and `empty_cycles_flags_index` index by index, `ξ_i = r - ζ_{n-i}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace EmptyCycles

open SkewGluing

variable {n r w : ℕ}

theorem profile_zeta_lt_xi (P : Profile n) (i : Fin (n + 1)) : P.zeta i < P.xi i := by
  have := P.r_pos i
  unfold Profile.xi; omega

theorem profile_xi_le (P : Profile n) (i : Fin (n + 1)) : P.xi i ≤ P.xi 0 :=
  P.xi_strictAnti.antitone (Fin.zero_le i)

/-- **`rt:empty-cycles`, `g = 1`, flag form.**  `X_J = r - Y_J`. -/
theorem empty_cycles_flags (P : Profile n) (h : EmptyCyclesData P.cells r w)
    (hg : Nat.gcd r w = 1) :
    Finset.univ.image P.xi = (Finset.univ.image P.zeta).image fun z => (r : ℤ) - z := by
  have hr : P.xi 0 = r := by rw [← Profile.span_cells, h.span_eq]
  rw [Finset.image_image]
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  by_cases hkr : k = r
  · subst hkr
    exact ⟨fun _ => ⟨Fin.last n, by rw [P.zeta_last]; ring⟩, fun _ => ⟨0, hr⟩⟩
  by_cases hk : 1 ≤ k ∧ k < r
  · obtain ⟨hk1, hk2⟩ := hk
    have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have e := h.wordB_eq_wordA_reflect hg (k := k.toNat) (by omega) (by omega)
    rw [hk', show (((r - k.toNat : ℕ) : ℤ)) = r - k by omega] at e
    rw [Endpoints.wordB_cells P hk1 (by omega), Endpoints.wordA_cells P (by omega) (by omega)] at e
    have hB : (∃ i, P.xi i = k) ↔ ∃ i, P.zeta i = r - k := by
      by_cases h1 : ∃ i, P.xi i = k <;> by_cases h2 : ∃ i, P.zeta i = (r : ℤ) - k <;>
        simp_all
    rw [hB]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by omega⟩, fun ⟨i, hi⟩ => ⟨i, by omega⟩⟩
  · constructor
    · rintro ⟨i, rfl⟩
      have := P.xi_pos i
      have := profile_xi_le P i
      omega
    · rintro ⟨i, hi⟩
      have := P.zeta_nonneg i
      have := profile_zeta_lt_xi P i
      have := profile_xi_le P i
      omega

/-- **`rt:empty-cycles`, `g = 1`, flag form by index.**  `ξ_i = r - ζ_{n - i}`. -/
theorem empty_cycles_flags_index (P : Profile n) (h : EmptyCyclesData P.cells r w)
    (hg : Nat.gcd r w = 1) (i : Fin (n + 1)) : P.xi i = r - P.zeta i.rev := by
  have hs := empty_cycles_flags P h hg
  rw [Finset.image_image] at hs
  set f : Fin (n + 1) → ℤ := (fun z => (r : ℤ) - z) ∘ P.zeta ∘ Fin.rev with hf
  have hmono : StrictAnti f := by
    intro a b hab
    simp only [hf, Function.comp]
    have := P.zeta_strictAnti (Fin.rev_lt_rev.2 hab)
    omega
  have himg : Finset.univ.image f = Finset.univ.image ((fun z => (r : ℤ) - z) ∘ P.zeta) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hf, Function.comp]
    exact ⟨fun ⟨a, ha⟩ => ⟨a.rev, ha⟩, fun ⟨a, ha⟩ => ⟨a.rev, by rw [Fin.rev_rev]; exact ha⟩⟩
  rw [← himg] at hs
  have key : ∀ g₁ g₂ : Fin (n + 1) → ℤ, StrictAnti g₁ → StrictAnti g₂ →
      Finset.univ.image g₁ = Finset.univ.image g₂ → g₁ = g₂ := by
    intro g₁ g₂ h₁ h₂ he
    refine (h₁.range_inj_of_wellFoundedGT h₂).1 ?_
    rw [← Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      ← Finset.coe_image, he]
  have := congrFun (key _ _ P.xi_strictAnti hmono hs) i
  simpa [hf] using this

end EmptyCycles

end SkewRibbonRecognition
