/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSumForm.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPairAlgebra

/-!
# The paired reference edge depends only on the sums of the references and of the corners

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): "The two self derivatives add to the derivative
of the reference sum `A + B + (λ_j^+ + λ_j^-) E_0`, which agrees on both boards as a rational
identity in the letters.  The two edge corrections add with the common coefficient
`(λ_k^+ + λ_k^-) - (λ_j^+ + λ_j^-)`.  Thus the paired reference answers agree modulo the corner line
without matching the individual references across boards."

For `u ∈ R_0`, a reference `A` with `B = A^*` and corners `(a, b)`, `(a', b')` at the two ends:

* `edgePair_ref_form`: the paired reference edge is the corner-free paired edge plus
  `(a + b) Ω_A + (a' + b') Ψ_A`, with `Ω_A = E_0 T (1 - A) - E_0 M_{A u}` and
  `Ψ_A = M_{A u} E_0 - A T E_0`; only the corner sums enter (`EU_zero`, `VE_zero`).
* `EU_zero_gen`: `E_0 (M_u Y + M_{Y u}) = 0` as soon as `Y + Y^*` is a multiple of `E_0`.
* `hPair_of_sums`: if the paired actual edge is the paired edge of source heads that are a source
  reference `A_s` and `A_s^*` shifted by multiples of `E_0` (index by index), the reference sums of
  mate and source agree at the two ends (`B_t^+ + B_t^- = F_t^+ + F_t^-`), and the paired self
  derivatives of the references of the mate and of the source agree modulo `K E_0` (the derivative
  of equal sums), then the paired actual edge is the paired reference edge of the mate modulo
  `K E_0`.  No matching of `A` with a head of the source is used.
* `transverse_of_sums`: `eq:transverse` from these inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- `E_0 (M_u Y + M_{Y u}) = 0` for `u ∈ R_0` when `Y + Y^* ∈ K E_0`. -/
theorem EU_zero_gen {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (κ : K)
    (hY : adj (gram w W) Y + Y = κ • E0 w W) :
    E0 w W * (mulMat w u * Y + mulMat w (act Y u)) = 0 := by
  refine matrix_eq_of_forall_series fun x => ?_
  rw [← Matrix.mulVec_mulVec, E0_mulVec, rhoLin_apply]
  have t1 : rhoRow w W ⬝ᵥ ((mulMat w u * Y) *ᵥ coeffVec w x) =
      bilG W (coeffVec w u) (Y *ᵥ coeffVec w x) := by
    rw [← Matrix.mulVec_mulVec, rho_mulMat]
  have t2 : rhoRow w W ⬝ᵥ (mulMat w (act Y u) *ᵥ coeffVec w x) =
      bilG W (Y *ᵥ coeffVec w u) (coeffVec w x) := by
    rw [rho_mulMat, coeffVec_act]
  have t3 : bilG W (coeffVec w u) (Y *ᵥ coeffVec w x) =
      bilG W (adj (gram w W) Y *ᵥ coeffVec w u) (coeffVec w x) := (bilG_adj hW Y _ _).symm
  have hadj : adj (gram w W) Y = κ • E0 w W - Y := by rw [← hY]; abel
  have hEu : E0 w W *ᵥ coeffVec w u = 0 := E0_mulVec_of_mem hu
  have hAu : adj (gram w W) Y *ᵥ coeffVec w u = -(Y *ᵥ coeffVec w u) := by
    rw [hadj, Matrix.sub_mulVec, Matrix.smul_mulVec, hEu]; simp
  have hneg : ∀ a b : Fin (w + 1) → K, bilG W (-a) b = -bilG W a b := fun a b => by
    simp [bilG, neg_dotProduct]
  have h1 : rhoRow w W ⬝ᵥ ((mulMat w u * Y + mulMat w (act Y u)) *ᵥ coeffVec w x) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, t1, t2, t3, hAu, hneg]
    ring
  rw [h1]; simp

/-- **The paired reference edge depends only on the sums of the corners.** -/
theorem edgePair_ref_form {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (a b a' b' : K) :
    edgeBlock (A + a • E0 w W) (A + a' • E0 w W) (mulMat w (act A u)) (mulMat w u) +
      edgeBlock (adj (gram w W) A + b • E0 w W) (adj (gram w W) A + b' • E0 w W)
        (mulMat w (act (adj (gram w W) A) u)) (mulMat w u) =
    edgeBlock A A (mulMat w (act A u)) (mulMat w u) +
      edgeBlock (adj (gram w W) A) (adj (gram w W) A) (mulMat w (act (adj (gram w W) A) u))
        (mulMat w u) +
      (a + b) • (E0 w W * mulMat w u * (1 - A) - E0 w W * mulMat w (act A u)) +
      (a' + b') • (mulMat w (act A u) * E0 w W - A * mulMat w u * E0 w W) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  set B := adj (gram w W) A with hB
  have hETE := ETE_zero (W := W) u hu
  have hD : adj (gram w W) (A - B) = -(A - B) := adj_D hGu hsym A
  have h1 := EU_zero hW u (A - B) hD
  have h2 := VE_zero (W := W) u (A - B)
  rw [act_sub, mulMat_sub] at h1 h2
  rw [edgeBlock_shift _ _ _ _ _ hETE, edgeBlock_shift _ _ _ _ _ hETE]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at h1 h2
  simp only [edgeBlock, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_one, smul_sub,
    add_smul]
  linear_combination (norm := module) b • h1 - b' • h2

/-- **`hPair` of `transverse_identity` from the sum comparison, source in the first orientation.** -/
theorem hPair_of_sums_core {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (As : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : ℕ → K)
    (hF : ∀ t, (t = j ∨ t = d ∨ t = k) →
      Fp t = As + α t • E0 w W ∧ Fm t = adj (gram w W) As + β t • E0 w W)
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp k) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
        edgeBlock (Fm k) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u))
    (hRj : S.Bp j + S.Bm j = Fp j + Fm j) (hRk : S.Bp k + S.Bm k = Fp k + Fm k)
    (hself : ∃ c : K,
      edgeBlock (S.A + S.lamP j • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM j • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) =
      edgeBlock (As + α j • E0 w W) (As + α j • E0 w W) (mulMat w (act As u)) (mulMat w u) +
        edgeBlock (adj (gram w W) As + β j • E0 w W) (adj (gram w W) As + β j • E0 w W)
          (mulMat w (act (adj (gram w W) As) u)) (mulMat w u) + c • E0 w W) :
    ∃ c : K,
      edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) + c • E0 w W := by
  obtain ⟨c, hc⟩ := hself
  have hact : ∀ (X' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K),
      act (X' + c • E0 w W) u = act X' u := fun X' c => by
    rw [act_add, act_E0_smul_zero c u hu, add_zero]
  obtain ⟨hk1, hk2⟩ := hF k (Or.inr (Or.inr rfl))
  obtain ⟨hj1, hj2⟩ := hF j (Or.inl rfl)
  obtain ⟨hd1, hd2⟩ := hF d (Or.inr (Or.inl rfl))
  rw [hk1, hk2, hj1, hj2, hd1, hd2, hact, hact] at hsum
  have hB : S.B = adj (gram w W) S.A := rfl
  -- the three forms
  have fS := edgePair_ref_form hW u hu As (α k) (β k) (α j) (β j)
  have fM := edgePair_ref_form hW u hu S.A (S.lamP k) (S.lamM k) (S.lamP j) (S.lamM j)
  have fM0 := edgePair_ref_form hW u hu S.A (S.lamP j) (S.lamM j) (S.lamP j) (S.lamM j)
  have fS0 := edgePair_ref_form hW u hu As (α j) (β j) (α j) (β j)
  rw [← hB] at fM fM0
  -- the reference sums
  have hsj : S.A + S.B + (S.lamP j + S.lamM j) • E0 w W =
      As + adj (gram w W) As + (α j + β j) • E0 w W := by
    rw [← S.Bp_add_Bm, hRj, hj1, hj2]
    simp only [add_smul]; abel
  have hsk : S.A + S.B + (S.lamP k + S.lamM k) • E0 w W =
      As + adj (gram w W) As + (α k + β k) • E0 w W := by
    rw [← S.Bp_add_Bm, hRk, hk1, hk2]
    simp only [add_smul]; abel
  -- `Y = A - A_s` has `Y + Y^* ∈ K E_0`
  rw [hB] at hsj hsk
  have hY : adj (gram w W) (S.A - As) + (S.A - As) =
      ((α j + β j) - (S.lamP j + S.lamM j)) • E0 w W := by
    rw [adj_sub]
    linear_combination (norm := module) hsj
  have hΩ := EU_zero_gen hW u hu (S.A - As) _ hY
  rw [act_sub, mulMat_sub] at hΩ
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at hΩ
  -- the common corner-sum difference
  have hκ : ((S.lamP k + S.lamM k) - (S.lamP j + S.lamM j) - ((α k + β k) - (α j + β j))) •
      E0 w W = 0 := by
    linear_combination (norm := module) hsk - hsj
  have hκΩ : ((S.lamP k + S.lamM k) - (S.lamP j + S.lamM j) - ((α k + β k) - (α j + β j))) •
      (E0 w W * mulMat w u * (1 - S.A) - E0 w W * mulMat w (act S.A u)) = 0 := by
    have : ((S.lamP k + S.lamM k) - (S.lamP j + S.lamM j) - ((α k + β k) - (α j + β j))) •
        (E0 w W * mulMat w u * (1 - S.A) - E0 w W * mulMat w (act S.A u)) =
        (((S.lamP k + S.lamM k) - (S.lamP j + S.lamM j) - ((α k + β k) - (α j + β j))) •
          E0 w W) * mulMat w u * (1 - S.A) -
        (((S.lamP k + S.lamM k) - (S.lamP j + S.lamM j) - ((α k + β k) - (α j + β j))) •
          E0 w W) * mulMat w (act S.A u) := by
      simp only [Matrix.smul_mul, smul_sub]
    rw [this, hκ]; simp
  refine ⟨-c, ?_⟩
  rw [hsum, fS, fM]
  rw [fM0, fS0] at hc
  simp only [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_one, smul_sub] at hκΩ hΩ hc ⊢
  linear_combination (norm := module) (-1 : K) • hc + ((α k + β k) - (α j + β j)) • hΩ - hκΩ

/-- **`hPair` of `transverse_identity` from the sum comparison.**  The source heads at the windows
`j`, `d`, `k` are a source reference `A_s` and `A_s^*` shifted by multiples of `E_0`, in this
reading or exchanged (`hF`); the paired actual edge is the paired edge of the source heads (`hsum`,
`edge_pair_common`); the reference sums of mate and source agree at `j` and `k` (`hRj`, `hRk`:
`B_t^+ + B_t^-` is the paired projection block, common to the boards); the paired self derivatives
of the references of the mate at `j` and of the source agree modulo `K E_0` (`hself`: the derivative
of the equal sums).  Then the paired actual edge is the paired reference edge of the mate modulo
`K E_0`; the reference `A` of the mate is not matched with a head of the source. -/
theorem hPair_of_sums {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (As : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : ℕ → K)
    (hF : (∀ t, (t = j ∨ t = d ∨ t = k) →
        Fp t = As + α t • E0 w W ∧ Fm t = adj (gram w W) As + β t • E0 w W) ∨
      (∀ t, (t = j ∨ t = d ∨ t = k) →
        Fp t = adj (gram w W) As + β t • E0 w W ∧ Fm t = As + α t • E0 w W))
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp k) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
        edgeBlock (Fm k) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u))
    (hRj : S.Bp j + S.Bm j = Fp j + Fm j) (hRk : S.Bp k + S.Bm k = Fp k + Fm k)
    (hself : ∃ c : K,
      edgeBlock (S.A + S.lamP j • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM j • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) =
      edgeBlock (As + α j • E0 w W) (As + α j • E0 w W) (mulMat w (act As u)) (mulMat w u) +
        edgeBlock (adj (gram w W) As + β j • E0 w W) (adj (gram w W) As + β j • E0 w W)
          (mulMat w (act (adj (gram w W) As) u)) (mulMat w u) + c • E0 w W) :
    ∃ c : K,
      edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (S.A + S.lamP k • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM k • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) + c • E0 w W := by
  rcases hF with hF | hF
  · exact hPair_of_sums_core hW S u hu j d k Fp Fm As α β hF hsum hRj hRk hself
  · exact hPair_of_sums_core hW S u hu j d k Fm Fp As α β (fun t ht => ⟨(hF t ht).2, (hF t ht).1⟩)
      (hsum.trans (add_comm _ _)) (hRj.trans (add_comm _ _)) (hRk.trans (add_comm _ _)) hself

/-- **`eq:transverse` at `(j, d, k)` from the sum comparison**, without a swap hypothesis. -/
theorem transverse_of_sums {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (As : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α β : ℕ → K)
    (hF : (∀ t, (t = j ∨ t = d ∨ t = k) →
        Fp t = As + α t • E0 w W ∧ Fm t = adj (gram w W) As + β t • E0 w W) ∨
      (∀ t, (t = j ∨ t = d ∨ t = k) →
        Fp t = adj (gram w W) As + β t • E0 w W ∧ Fm t = As + α t • E0 w W))
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp k) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
        edgeBlock (Fm k) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u))
    (hRj : S.Bp j + S.Bm j = Fp j + Fm j) (hRk : S.Bp k + S.Bm k = Fp k + Fm k)
    (hself : ∃ c : K,
      edgeBlock (S.A + S.lamP j • E0 w W) (S.A + S.lamP j • E0 w W) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM j • E0 w W) (S.B + S.lamM j • E0 w W) (mulMat w (act S.B u))
          (mulMat w u) =
      edgeBlock (As + α j • E0 w W) (As + α j • E0 w W) (mulMat w (act As u)) (mulMat w u) +
        edgeBlock (adj (gram w W) As + β j • E0 w W) (adj (gram w W) As + β j • E0 w W)
          (mulMat w (act (adj (gram w W) As) u)) (mulMat w u) + c • E0 w W) :
    Transverse S u j d k :=
  transverse_identity S u hu j d k
    (hPair_of_sums hW S u hu j d k Fp Fm As α β hF hsum hRj hRk hself)

end SkewRestorationClock.Operators
