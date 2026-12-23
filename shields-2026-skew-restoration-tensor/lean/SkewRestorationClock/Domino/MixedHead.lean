/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedHead.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.MixedMod

/-!
# The mixed identity modulo `z^M` for four cyclic operators

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:mixed`) and «Signed levels on the two actual copies» (`lem:lift-horizon`): "The
error ideal `z^{2p+w+1}` is preserved by multiplication by nonnegative series and by all these
projections", here for an arbitrary exponent `M`.

`mixed_modM`: four matrices over `K⟦t⟧` whose operators on `𝒜 = K⟦z⟧` preserve the ideal `(z^M)`,
with the common sum and common motion sum of the operators vanishing through degree `M - 1` on
every input, satisfy the mixed identity for `D = P₁ - P₃`, `B = P₁ - P₄` through degree `M - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {K : Type*} [Field K] {p : ℕ}

/-- The ideal `(z^M)`. -/
noncomputable def IM (K : Type*) [Field K] (M : ℕ) : Ideal K⟦X⟧ := Ideal.span {(X : K⟦X⟧) ^ M}

theorem mem_IM {M : ℕ} {x : K⟦X⟧} : x ∈ IM K M ↔ ∀ n, n < M → coeff n x = 0 := by
  rw [IM, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

section Quotient

variable {M : ℕ}

/-- The descent of a function preserving the ideal to the quotient. -/
noncomputable def dfunM (f : K⟦X⟧ → K⟦X⟧) (r : K⟦X⟧ ⧸ IM K M) : K⟦X⟧ ⧸ IM K M :=
  Ideal.Quotient.mk _ (f (Function.surjInv Ideal.Quotient.mk_surjective r))

theorem dfunM_mk (f : K⟦X⟧ →+ K⟦X⟧) (hf : ∀ x ∈ IM K M, f x ∈ IM K M) (x : K⟦X⟧) :
    dfunM (M := M) f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := by
  unfold dfunM
  set y := Function.surjInv Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (IM K M) x) with hy
  have h : Ideal.Quotient.mk (IM K M) y = Ideal.Quotient.mk (IM K M) x :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective _
  have h2 : y - x ∈ IM K M := Ideal.Quotient.eq.mp h
  have h3 := hf _ h2
  rw [map_sub] at h3
  exact Ideal.Quotient.eq.mpr (by simpa using h3)

/-- The descent of an additive endomorphism preserving the ideal to the quotient. -/
noncomputable def descendM (f : K⟦X⟧ →+ K⟦X⟧) (hf : ∀ x ∈ IM K M, f x ∈ IM K M) :
    (K⟦X⟧ ⧸ IM K M) →+ (K⟦X⟧ ⧸ IM K M) where
  toFun := dfunM (M := M) f
  map_zero' := by
    have := dfunM_mk (M := M) f hf 0
    rw [map_zero, map_zero, map_zero] at this
    exact this
  map_add' := fun r s => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← map_add, dfunM_mk f hf, dfunM_mk f hf, dfunM_mk f hf, map_add, map_add]

theorem descendM_mk (f : K⟦X⟧ →+ K⟦X⟧) (hf : ∀ x ∈ IM K M, f x ∈ IM K M) (x : K⟦X⟧) :
    descendM f hf (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := dfunM_mk f hf x

/-- **The mixed identity through degree `M - 1`.** -/
theorem mixed_modM (hp : 0 < p) (P1 P2 P3 P4 : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hP1 : ∀ x ∈ IM K M, cycHom P1 x ∈ IM K M) (hP2 : ∀ x ∈ IM K M, cycHom P2 x ∈ IM K M)
    (hP3 : ∀ x ∈ IM K M, cycHom P3 x ∈ IM K M) (hP4 : ∀ x ∈ IM K M, cycHom P4 x ∈ IM K M)
    (hsum : ∀ x n, n < M → coeff n (cycApply ((P1 + P2) - (P3 + P4)) x) = 0)
    (hmot : ∀ f y n, n < M →
      coeff n (cycApply ((motMat P1 f + motMat P2 f) - (motMat P3 f + motMat P4 f)) y) = 0)
    (x y : K⟦X⟧) {n : ℕ} (hn : n < M) :
    coeff n (mixErrA (P1 - P3) (P1 - P4) x y) = 0 := by
  have hO : ∀ (P : Matrix (Fin p) (Fin p) K⟦X⟧) (hP : ∀ x ∈ IM K M, cycHom P x ∈ IM K M) z,
      descendM (cycHom P) hP (Ideal.Quotient.mk (IM K M) z) =
        Ideal.Quotient.mk (IM K M) (cycApply P z) := fun P hP z => descendM_mk _ _ z
  set q1 := descendM (cycHom P1) hP1
  set q2 := descendM (cycHom P2) hP2
  set q3 := descendM (cycHom P3) hP3
  set q4 := descendM (cycHom P4) hP4
  have hs : ∀ z : K⟦X⟧ ⧸ IM K M, q1 z + q2 z = q3 z + q4 z := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q1, q2, q3, q4, hO]
    rw [← map_add, ← map_add, Ideal.Quotient.eq, ← cycApply_add, ← cycApply_add, ← cycApply_sub,
      mem_IM]
    intro m hm
    exact hsum x m hm
  have hmk : ∀ (P : Matrix (Fin p) (Fin p) K⟦X⟧) (hP : ∀ x ∈ IM K M, cycHom P x ∈ IM K M)
      (f y : K⟦X⟧), motion (descendM (cycHom P) hP) (Ideal.Quotient.mk (IM K M) f)
        (Ideal.Quotient.mk (IM K M) y) =
      Ideal.Quotient.mk (IM K M) (cycApply P f * cycApply P y - cycApply P (cycApply P f * y) +
        cycApply P (f * (y - cycApply P y))) := by
    intro P hP f y
    rw [motion_apply]
    simp only [hO P hP, map_add, ← map_mul, ← map_sub]
  have hm : ∀ f y : K⟦X⟧ ⧸ IM K M, motion q1 f y + motion q2 f y = motion q3 f y + motion q4 f y := by
    intro f y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hmk P1 hP1, hmk P2 hP2, hmk P3 hP3, hmk P4 hP4, ← map_add, ← map_add, Ideal.Quotient.eq,
      mem_IM]
    intro m hm
    have := hmot f y m hm
    rw [cycApply_sub, cycApply_add, cycApply_add, cycApply_motMat hp, cycApply_motMat hp,
      cycApply_motMat hp, cycApply_motMat hp] at this
    exact this
  have h := mixed_identity q1 q3 q4 q2 hs hm (Ideal.Quotient.mk (IM K M) x)
    (Ideal.Quotient.mk (IM K M) y)
  simp only [q1, q2, q3, q4, AddMonoidHom.sub_apply, hO, ← map_mul, ← map_sub, ← map_add] at h
  have h2 := Ideal.Quotient.eq.mp h
  rw [mem_IM] at h2
  have h3 := h2 n hn
  unfold mixErrA
  simp only [cycApply_sub, map_sub, map_add] at h3 ⊢
  exact h3

end Quotient

end SkewRestorationClock.Domino
