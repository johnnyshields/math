/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPerIndex.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPairAlgebra3

/-!
# The source heads are the references shifted by multiples of `E_0`, index by index

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): "The source has its own references with all deviations zero."

Let `F_t^±` be the principal projection blocks of the source at the internal windows `t p`.  If each
reading differs from its value at the window `1` by a multiple of `E_0` (`blk_projOp_sub_E0`), if
the
star duality `F_{M-t}^+ = (F_t^-)^*` holds, and if the reference `A` of the mate agrees with `F_1^+`
or
with `F_1^-` modulo `K E_0`, then at every internal window `t` the plus source head is `A + α_t E_0`
and the
minus source head `A^* + β_t E_0` (`perIndex_of_swap`), or the two readings are exchanged.  This is
the
input `hF` of `transverse_of_source3`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

/-- **Per-index source references from one matching head.** -/
theorem perIndex_of_swap (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hP : ∀ t, 1 ≤ t → t < M → ∃ c : K, Fp t = Fp 1 + c • E0 w W)
    (hM : ∀ t, 1 ≤ t → t < M → ∃ c : K, Fm t = Fm 1 + c • E0 w W)
    (hstar : ∀ t, 1 ≤ t → t < M → Fp (M - t) = adj (gram w W) (Fm t))
    (hswap : (∃ c : K, A = Fp 1 + c • E0 w W) ∨ (∃ c : K, A = Fm 1 + c • E0 w W)) :
    ∃ α β : ℕ → K,
      (∀ t, 1 ≤ t → t < M → Fp t = A + α t • E0 w W ∧
        Fm t = adj (gram w W) A + β t • E0 w W) ∨
      (∀ t, 1 ≤ t → t < M → Fp t = adj (gram w W) A + β t • E0 w W ∧
        Fm t = A + α t • E0 w W) := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  rcases hswap with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hB : adj (gram w W) (Fp 1) = adj (gram w W) A - c • E0 w W := by
      rw [hc, adj_add, adj_smul, adj_E0 hW]; abel
    have key : ∀ t, 1 ≤ t → t < M → ∃ a b : K, Fp t = A + a • E0 w W ∧
        Fm t = adj (gram w W) A + b • E0 w W := by
      intro t ht1 ht2
      obtain ⟨a', ha'⟩ := hP t ht1 ht2
      obtain ⟨b', hb'⟩ := hP (M - t) (by omega) (by omega)
      refine ⟨a' - c, b' - c, ?_, ?_⟩
      · rw [ha', hc]; module
      · have h2 : Fm t = adj (gram w W) (Fp (M - t)) := by
          rw [hstar t ht1 ht2, adj_adj hGu hsym]
        rw [h2, hb', adj_add, adj_smul, adj_E0 hW, hB]; module
    choose! a b hab using key
    exact ⟨a, b, Or.inl fun t h1 h2 => hab t h1 h2⟩
  · have hB : adj (gram w W) (Fm 1) = adj (gram w W) A - c • E0 w W := by
      rw [hc, adj_add, adj_smul, adj_E0 hW]; abel
    have key : ∀ t, 1 ≤ t → t < M → ∃ a b : K, Fm t = A + a • E0 w W ∧
        Fp t = adj (gram w W) A + b • E0 w W := by
      intro t ht1 ht2
      obtain ⟨a', ha'⟩ := hM t ht1 ht2
      obtain ⟨b', hb'⟩ := hM (M - t) (by omega) (by omega)
      refine ⟨a' - c, b' - c, ?_, ?_⟩
      · rw [ha', hc]; module
      · have h2 : Fp t = adj (gram w W) (Fm (M - t)) := by
          have := hstar (M - t) (by omega) (by omega)
          rw [show M - (M - t) = t by omega] at this
          exact this
        rw [h2, hb', adj_add, adj_smul, adj_E0 hW, hB]; module
    choose! a b hab using key
    exact ⟨a, b, Or.inr fun t h1 h2 => ⟨(hab t h1 h2).2, (hab t h1 h2).1⟩⟩

/-- **`eq:transverse` at `(j, d, k)` from the source heads that differ by multiples of `E_0`.**  The
source heads of each reading differ from the window `1` by multiples of `E_0`, the reference of the
mate
agrees with a source head at the window `1` modulo `K E_0`, the paired actual edge is the paired
edge of
the source heads at `j`, `d`, `k`, and the corners of the mate at `j`, `k` are those of the source
heads
in some order. -/
theorem transverse_of_shifts (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (j d k : ℕ)
    (hj1 : 1 ≤ j) (hjM : j < M) (hd1 : 1 ≤ d) (hdM : d < M) (hk1 : 1 ≤ k) (hkM : k < M)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hP : ∀ t, 1 ≤ t → t < M → ∃ c : K, Fp t = Fp 1 + c • E0 w W)
    (hM : ∀ t, 1 ≤ t → t < M → ∃ c : K, Fm t = Fm 1 + c • E0 w W)
    (hstar : ∀ t, 1 ≤ t → t < M → Fp (M - t) = adj (gram w W) (Fm t))
    (hswap : (∃ c : K, S.A = Fp 1 + c • E0 w W) ∨ (∃ c : K, S.A = Fm 1 + c • E0 w W))
    (hsum : edgeBlock (S.Bp k) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
        edgeBlock (S.Bm k) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp k) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
        edgeBlock (Fm k) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u))
    (hck : (corner (S.Bp k) = corner (Fp k) ∧ corner (S.Bm k) = corner (Fm k)) ∨
      (corner (S.Bp k) = corner (Fm k) ∧ corner (S.Bm k) = corner (Fp k)))
    (hcj : (corner (S.Bp j) = corner (Fp j) ∧ corner (S.Bm j) = corner (Fm j)) ∨
      (corner (S.Bp j) = corner (Fm j) ∧ corner (S.Bm j) = corner (Fp j))) :
    Transverse S u j d k := by
  obtain ⟨α, β, hF⟩ := perIndex_of_swap hW S.A Fp Fm hP hM hstar hswap
  have hB : S.B = adj (gram w W) S.A := rfl
  refine transverse_of_source3 hW S u hu j d k Fp Fm α β hsum ?_ hck hcj
  have hmem : ∀ t, (t = j ∨ t = d ∨ t = k) → 1 ≤ t ∧ t < M := by
    rintro t (rfl | rfl | rfl) <;> omega
  rcases hF with hF | hF
  · exact Or.inl fun t ht => by
      obtain ⟨h1, h2⟩ := hmem t ht
      rw [hB]; exact hF t h1 h2
  · exact Or.inr fun t ht => by
      obtain ⟨h1, h2⟩ := hmem t ht
      rw [hB]; exact hF t h1 h2

end SkewRestorationClock.Operators
