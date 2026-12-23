/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSumDeriv.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSumForm

/-!
# The paired self derivatives agree: the derivative of the equal reference sums

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): "The two self derivatives add to the derivative of
the reference sum `A + B + (λ_j^+ + λ_j^-) E_0`, which agrees on both boards as a rational identity
in the letters."

`hself_of_derivation`: let `D` be a derivation of `K`.  The references of the mate satisfy the low
derivative `∂_u L ≡ L T (1 - L) + [M_{A^+ u}, L]` modulo `K E_0` for every shift `L = A + μ E_0`,
`B + μ E_0` (`ref_derivatives`), the heads of the source at the window `j` satisfy the self motion
of a principal block (`head_low_derivative`), and the multipliers `M_{A u}`, `M_{A^+ u}` differ by a
scalar (first-row differences).  If the reference sums of mate and source agree at `j`, then the
paired self derivatives agree modulo `K E_0`: apply `D` to the equal sums.  The scalar differences of
the multipliers drop out of the commutators.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- A scalar shift of `act X u` is a scalar shift of the multiplier matrix. -/
theorem mulMat_act_shift (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) (a : K)
    (h : act X u = act Y u + a • (1 : K⟦X⟧)) :
    mulMat w (act X u) = mulMat w (act Y u) + a • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
  rw [h, mulMat_add]
  congr 1
  ext a' b
  simp only [mulMat_apply, Matrix.smul_apply, Matrix.one_apply, coeff_smul, coeff_one,
    smul_eq_mul]
  by_cases hab : a' = b
  · subst hab; simp
  · have h1 : ¬ ((a' : ℕ) - b = 0 ∧ (b : ℕ) ≤ a') := fun ⟨h2, h3⟩ => hab (Fin.ext (by omega))
    split_ifs <;> simp_all

/-- **The paired self derivatives of the references of the mate and of the source agree modulo
`K E_0`** (the derivative of the equal reference sums). -/
theorem hself_of_derivation {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (D : Derivation ℤ K K)
    (u : K⟦X⟧) (j : ℕ) (Ap Am F0p F0m As : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : K)
    (hrefP : ∀ μ : K, ∃ c : K, matD D (S.A + μ • E0 w W) =
      (S.A + μ • E0 w W) * mulMat w u * (1 - (S.A + μ • E0 w W)) +
        (mulMat w (act Ap u) * (S.A + μ • E0 w W) - (S.A + μ • E0 w W) * mulMat w (act Ap u)) +
        c • E0 w W)
    (hrefM : ∀ μ : K, ∃ c : K, matD D (S.B + μ • E0 w W) =
      (S.B + μ • E0 w W) * mulMat w u * (1 - (S.B + μ • E0 w W)) +
        (mulMat w (act Am u) * (S.B + μ • E0 w W) - (S.B + μ • E0 w W) * mulMat w (act Am u)) +
        c • E0 w W)
    (hZA : ∃ a : K, act S.A u = act Ap u + a • (1 : K⟦X⟧))
    (hZB : ∃ b : K, act S.B u = act Am u + b • (1 : K⟦X⟧))
    (hsrcP : ∃ c : K, matD D (As + α • E0 w W) =
      (As + α • E0 w W) * mulMat w u * (1 - (As + α • E0 w W)) +
        (mulMat w (act F0p u) * (As + α • E0 w W) - (As + α • E0 w W) * mulMat w (act F0p u)) +
        c • E0 w W)
    (hsrcM : ∃ c : K, matD D (adj (gram w W) As + β • E0 w W) =
      (adj (gram w W) As + β • E0 w W) * mulMat w u * (1 - (adj (gram w W) As + β • E0 w W)) +
        (mulMat w (act F0m u) * (adj (gram w W) As + β • E0 w W) -
          (adj (gram w W) As + β • E0 w W) * mulMat w (act F0m u)) + c • E0 w W)
    (hZs : ∃ a : K, act As u = act F0p u + a • (1 : K⟦X⟧))
    (hZsB : ∃ b : K, act (adj (gram w W) As) u = act F0m u + b • (1 : K⟦X⟧))
    (hsumj : S.A + S.B + (S.lamP j + S.lamM j) • E0 w W =
      As + adj (gram w W) As + (α + β) • E0 w W) :
    ∃ c : K,
      edgeBlock (S.A + S.lamP j • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM j • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) =
      edgeBlock (As + α • E0 w W) (As + α • E0 w W) (mulMat w (act As u)) (mulMat w u) +
        edgeBlock (adj (gram w W) As + β • E0 w W) (adj (gram w W) As + β • E0 w W)
          (mulMat w (act (adj (gram w W) As) u)) (mulMat w u) + c • E0 w W := by
  obtain ⟨c1, h1⟩ := hrefP (S.lamP j)
  obtain ⟨c2, h2⟩ := hrefM (S.lamM j)
  obtain ⟨c3, h3⟩ := hsrcP
  obtain ⟨c4, h4⟩ := hsrcM
  obtain ⟨a1, ha1⟩ := hZA
  obtain ⟨a2, ha2⟩ := hZB
  obtain ⟨a3, ha3⟩ := hZs
  obtain ⟨a4, ha4⟩ := hZsB
  have hd : matD D (S.A + S.lamP j • E0 w W) + matD D (S.B + S.lamM j • E0 w W) =
      matD D (As + α • E0 w W) + matD D (adj (gram w W) As + β • E0 w W) := by
    rw [← matD_add, ← matD_add]
    congr 1
    linear_combination (norm := module) hsumj
  rw [h1, h2, h3, h4] at hd
  rw [mulMat_act_shift _ _ u a1 ha1, mulMat_act_shift _ _ u a2 ha2,
    mulMat_act_shift _ _ u a3 ha3, mulMat_act_shift _ _ u a4 ha4]
  refine ⟨c3 + c4 - c1 - c2, ?_⟩
  simp only [edgeBlock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_add,
    smul_sub, add_smul, sub_smul] at hd ⊢
  linear_combination (norm := module) hd

/-- **`eq:transverse` at `(j, d, k)` from the sum comparison and the derivatives of the references.**
No swap hypothesis: the reference `A` of the mate is not matched with a head of the source.  Inputs:
the source heads at `j`, `d`, `k` are a source reference `A_s` and `A_s^*` shifted by multiples of
`E_0` (`hF`, in this reading or exchanged); the paired actual edge is the paired edge of the source
heads (`hsum`); the reference sums agree at `j` and `k` (`hRj`, `hRk`); the low derivatives of the
references of the mate and of the source heads at `j`, and the scalar alignment of the multipliers
(`hrefP`, `hrefM`, `hZA`, `hZB`, `hsrcP`, `hsrcM`, `hZs`, `hZsB`), for one derivation `D`. -/
theorem transverse_of_derivation {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (D : Derivation ℤ K K)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Ap Am F0p F0m As : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : ℕ → K)
    (hF : (∀ t, (t = j ∨ t = d ∨ t = k) →
        Fp t = As + α t • E0 w W ∧ Fm t = adj (gram w W) As + β t • E0 w W) ∨
      (∀ t, (t = j ∨ t = d ∨ t = k) →
        Fp t = adj (gram w W) As + β t • E0 w W ∧ Fm t = As + α t • E0 w W))
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp k) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
        edgeBlock (Fm k) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u))
    (hRj : S.Bp j + S.Bm j = Fp j + Fm j) (hRk : S.Bp k + S.Bm k = Fp k + Fm k)
    (hrefP : ∀ μ : K, ∃ c : K, matD D (S.A + μ • E0 w W) =
      (S.A + μ • E0 w W) * mulMat w u * (1 - (S.A + μ • E0 w W)) +
        (mulMat w (act Ap u) * (S.A + μ • E0 w W) - (S.A + μ • E0 w W) * mulMat w (act Ap u)) +
        c • E0 w W)
    (hrefM : ∀ μ : K, ∃ c : K, matD D (S.B + μ • E0 w W) =
      (S.B + μ • E0 w W) * mulMat w u * (1 - (S.B + μ • E0 w W)) +
        (mulMat w (act Am u) * (S.B + μ • E0 w W) - (S.B + μ • E0 w W) * mulMat w (act Am u)) +
        c • E0 w W)
    (hZA : ∃ a : K, act S.A u = act Ap u + a • (1 : K⟦X⟧))
    (hZB : ∃ b : K, act S.B u = act Am u + b • (1 : K⟦X⟧))
    (hsrcP : ∃ c : K, matD D (As + α j • E0 w W) =
      (As + α j • E0 w W) * mulMat w u * (1 - (As + α j • E0 w W)) +
        (mulMat w (act F0p u) * (As + α j • E0 w W) -
          (As + α j • E0 w W) * mulMat w (act F0p u)) + c • E0 w W)
    (hsrcM : ∃ c : K, matD D (adj (gram w W) As + β j • E0 w W) =
      (adj (gram w W) As + β j • E0 w W) * mulMat w u *
          (1 - (adj (gram w W) As + β j • E0 w W)) +
        (mulMat w (act F0m u) * (adj (gram w W) As + β j • E0 w W) -
          (adj (gram w W) As + β j • E0 w W) * mulMat w (act F0m u)) + c • E0 w W)
    (hZs : ∃ a : K, act As u = act F0p u + a • (1 : K⟦X⟧))
    (hZsB : ∃ b : K, act (adj (gram w W) As) u = act F0m u + b • (1 : K⟦X⟧)) :
    Transverse S u j d k := by
  have hsumj : S.A + S.B + (S.lamP j + S.lamM j) • E0 w W =
      As + adj (gram w W) As + (α j + β j) • E0 w W := by
    rw [← S.Bp_add_Bm, hRj]
    rcases hF with hF | hF
    · obtain ⟨e1, e2⟩ := hF j (Or.inl rfl)
      rw [e1, e2]; simp only [add_smul]; abel
    · obtain ⟨e1, e2⟩ := hF j (Or.inl rfl)
      rw [e1, e2]; simp only [add_smul]; abel
  exact transverse_of_sums hW S u hu j d k Fp Fm As α β hF hsum hRj hRk
    (hself_of_derivation S D u j Ap Am F0p F0m As (α j) (β j) hrefP hrefM hZA hZB hsrcP hsrcM hZs
      hZsB hsumj)

end SkewRestorationClock.Operators
