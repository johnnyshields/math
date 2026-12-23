/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NormalEmbedding.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Windows.BordersDeriv

/-!
# A smaller letter field embeds at the normal of a monic prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "The defect vanishes on the normal, impossible since its smaller letter
field embeds there."

Let `f = h_S + γ` be a prime of `Λ` linear in the letter `h_S`, with `S` not a letter of `γ`.
An element of `Frac Λ` that is a quotient of polynomials free of `h_S` (`LetterFree S`) and whose
numerator lies in `(f)` after clearing a denominator prime to `f` (`FSmall f`, vanishing on the
normal of `f`) is zero (`eq_zero_of_letterFree_of_fSmall`): the specialization `h_S ↦ -γ` is the
identity on polynomials free of `h_S` and kills `f` (`eq_zero_of_mem_span_of_free`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows MvPolynomial

/-- **A polynomial free of `h_S` divisible by `h_S + γ`, `γ` free of `h_S`, is zero.**  The
specialization `h_S ↦ -γ` fixes polynomials free of `h_S` and sends `h_S + γ` to zero. -/
theorem eq_zero_of_mem_span_of_free {S : ℕ+} {γ a : Lambda} (hγ : S ∉ γ.vars) (ha : S ∉ a.vars)
    (hmem : a ∈ Ideal.span {(X S : Lambda) + γ}) : a = 0 := by
  classical
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨y, rfl⟩ := hmem
  let g : ℕ+ → Lambda := fun k => if k = S then -γ else X k
  let σ : Lambda →+* Lambda := eval₂Hom (C : ℚ →+* Lambda) g
  have hfix : ∀ p : Lambda, S ∉ p.vars → σ p = p := by
    intro p hp
    have h1 : eval₂Hom (C : ℚ →+* Lambda) g p = eval₂Hom (C : ℚ →+* Lambda) X p :=
      eval₂Hom_congr' rfl (fun i hi _ => by
        have : i ≠ S := fun h => hp (h ▸ hi)
        simp [g, this]) rfl
    rw [show σ p = eval₂Hom (C : ℚ →+* Lambda) g p from rfl, h1]
    exact eval₂_eta p
  have hf : σ ((X S : Lambda) + γ) = 0 := by
    rw [map_add, hfix γ hγ]
    simp [σ, g]
  rw [← hfix _ ha, map_mul, hf, zero_mul]

/-- `x ∈ Frac Λ` is a quotient of polynomials free of the letter `h_S`. -/
def LetterFree (S : ℕ+) (x : LambdaField) : Prop :=
  ∃ a b : Lambda, S ∉ a.vars ∧ S ∉ b.vars ∧ b ≠ 0 ∧
    x * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a

/-- **A nonzero element of the field of the letters free of `h_S` does not vanish on the normal
of `f = h_S + γ`.** -/
theorem eq_zero_of_letterFree_of_fSmall {S : ℕ+} {γ f : Lambda} (hf : Prime f)
    (hfγ : f = X S + γ) (hγ : S ∉ γ.vars) {x : LambdaField} (hx : LetterFree S x)
    (hs : FSmall f x) : x = 0 := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hb₁0, e₁⟩ := hx
  obtain ⟨a₂, b₂, ha₂, hb₂, e₂⟩ := hs
  have hinj := IsFractionRing.injective Lambda LambdaField
  have e3 : a₁ * b₂ = a₂ * b₁ := by
    apply hinj
    simp only [map_mul]
    rw [← e₁, ← e₂]; ring
  have hmem : a₁ * b₂ ∈ Ideal.span {f} := by
    rw [e3]; exact Ideal.mul_mem_right _ _ ha₂
  have hprime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have ha1 : a₁ ∈ Ideal.span {f} := (hprime.mem_or_mem hmem).resolve_right hb₂
  have h0 : a₁ = 0 := eq_zero_of_mem_span_of_free hγ ha₁ (hfγ ▸ ha1)
  rw [h0, map_zero] at e₁
  have hb : algebraMap Lambda LambdaField b₁ ≠ 0 :=
    fun h => hb₁0 (hinj (h.trans (map_zero _).symm))
  exact (mul_eq_zero.1 e₁).resolve_right hb

end SkewRestorationClock.Grid
