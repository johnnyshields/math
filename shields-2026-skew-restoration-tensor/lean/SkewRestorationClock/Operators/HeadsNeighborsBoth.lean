/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsNeighborsBoth.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsEdgePole
import SkewRestorationClock.Operators.HeadsFlags
import SkewRestorationClock.Operators.HeadsNeighbors

/-!
# `lem:neighbors`, both deviations nonzero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`), the second paragraph of its proof: "Suppose both deviations are
nonzero. ... Thus `X_k = X_1`."

`X_eq_of_Bp_eq`, `X_eq_of_Bm_eq`: two heads of one reading that coincide have equal deviations
(the corner of `E_0` is `W(0) ≠ 0`, the corner of `X_i` is zero).
`heads_eq_of_common_edge`: the end heads `B_1`, `B_k` of the spanning reading are the gauged padded
inverses `Gl L_1 Gr`, `Gl L_k Gr` of one regular square; if the paired edge contributions of the mate
and of the source agree, the source heads agree in the spanning reading, the last column of the
spanning internal head has the residue of `E_0` on each board, and everything at the two ends is
regular, then `B_1 = B_k` in that reading (`HeadsEdgePole.heads_pole_equal`, then
`HeadsFlags.heads_eq_of_pv_eq`).  `neighbors_both_plus`, `neighbors_both_minus`: the conclusion
`X_k = X_1` for a `HeadSplit`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries HahnSeries

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] {w : ℕ}

theorem corner_smul (c : K) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    corner (c • A) = c * corner A := by simp [corner]

theorem corner_sub (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    corner (A - B) = corner A - corner B := by simp [corner]

/-- Two plus heads that coincide have equal deviations. -/
theorem X_eq_of_Bp_eq {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    {i k : ℕ} (h : S.Bp i = S.Bp k) : S.X i = S.X k := by
  rw [S.plus, S.plus] at h
  have h1 : (S.lamP i - S.lamP k) • E0 w W = S.X k - S.X i := by
    rw [sub_smul]
    have : S.A + S.lamP i • E0 w W + S.X i - (S.A + S.lamP k • E0 w W + S.X k) = 0 := by
      rw [h]; simp
    linear_combination (norm := module) this
  have h2 := congrArg corner h1
  rw [corner_smul, corner_E0, corner_sub, S.corner_X, S.corner_X, sub_zero] at h2
  have h3 : S.lamP i - S.lamP k = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hW
  rw [h3, zero_smul] at h1
  exact (sub_eq_zero.mp h1.symm).symm

/-- Two minus heads that coincide have equal deviations. -/
theorem X_eq_of_Bm_eq {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    {i k : ℕ} (h : S.Bm i = S.Bm k) : S.X i = S.X k := by
  rw [S.minus, S.minus] at h
  have h1 : (S.lamM i - S.lamM k) • E0 w W = S.X i - S.X k := by
    rw [sub_smul]
    have : adj (gram w W) S.A + S.lamM i • E0 w W - S.X i -
        (adj (gram w W) S.A + S.lamM k • E0 w W - S.X k) = 0 := by
      rw [h]; simp
    linear_combination (norm := module) this
  have h2 := congrArg corner h1
  rw [corner_smul, corner_E0, corner_sub, S.corner_X, S.corner_X, sub_zero] at h2
  have h3 : S.lamM i - S.lamM k = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hW
  rw [h3, zero_smul] at h1
  exact (sub_eq_zero.mp h1.symm)

variable {F : Type*} [Field F] {ι : K →+* LaurentSeries F}

/-- **Equal end heads in the spanning reading.**  The end heads of the spanning reading are the
gauged padded inverses `Gl L_1 Gr`, `Gl L_k Gr` of the regular square `M`, with regular gauges having
regular inverses and regular `L_1`, `L_k`. -/
theorem heads_eq_of_common_edge
    {B1a Bka Bsa B1b Bkb Bsb C1a Cka Csa C1b Ckb Csb :
      Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hcommon : edgeSum1 B1a Bka Bsa + edgeSum1 B1b Bkb Bsb =
      edgeSum1 C1a Cka Csa + edgeSum1 C1b Ckb Csb)
    {M Gl Gr Gl' Gr' L1 Lk : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {C1 I1 Ck Ik : Finset (Fin (w + 1))}
    (hL1 : IsPaddedInverse M L1 C1 I1) (hLk : IsPaddedInverse M Lk Ck Ik)
    (h1 : B1a = Gl * L1 * Gr) (hk : Bka = Gl * Lk * Gr)
    (hGl : Gl' * Gl = 1) (hGr : Gr * Gr' = 1)
    (rGl' : RegMat ι Gl') (rGr' : RegMat ι Gr') (rGl : RegMat ι Gl) (rGr : RegMat ι Gr)
    (rL1 : RegMat ι L1) (rLk : RegMat ι Lk) (rM : RegMat ι M)
    (hB1b : RegMat ι B1b) (hBkb : RegMat ι Bkb)
    (hC1a : RegMat ι C1a) (hCka : RegMat ι Cka) (hC1b : RegMat ι C1b) (hCkb : RegMat ι Ckb)
    (hBsa : ∀ j, IsReg (ι (Bsa j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0))
    (hBsb : ∀ j, IsReg (ι (Bsb j (Fin.last w))))
    (hCsa : ∀ j, IsReg (ι (Csa j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0))
    (hCsb : ∀ j, IsReg (ι (Csb j (Fin.last w))))
    (hsrc : C1a = Cka) :
    B1a = Bka := by
  have r1 : RegMat ι B1a := by rw [h1]; exact (rGl.mul rL1).mul rGr
  have rk : RegMat ι Bka := by rw [hk]; exact (rGl.mul rLk).mul rGr
  have hp := heads_pole_equal hcommon r1 rk hB1b hBkb hC1a hCka hC1b hCkb hBsa hBsb hCsa hCsb hsrc
  rw [h1, hk] at hp ⊢
  exact (heads_eq_of_pv_eq hL1 hLk hGl hGr rGl' rGr' rGl rGr rL1 rLk rM hp).2.2

namespace HeadSplit

variable {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)

/-- The head `B_i^σ` of the reading `σ` (`true` for plus, `false` for minus). -/
def head (b : Bool) (i : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  bif b then S.Bp i else S.Bm i

/-- The paired edge contribution of the two readings from head `1` to head `k` with moving
multiplier at head `s`. -/
noncomputable def edgePair (k s : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  edgeSum1 (S.Bp 1) (S.Bp k) (S.Bp s) + edgeSum1 (S.Bm 1) (S.Bm k) (S.Bm s)

theorem edgePair_eq (k s : ℕ) (a : Bool) :
    S.edgePair k s = edgeSum1 (S.head a 1) (S.head a k) (S.head a s) +
      edgeSum1 (S.head (!a) 1) (S.head (!a) k) (S.head (!a) s) := by
  cases a <;> simp [edgePair, head, add_comm]

theorem X_eq_of_head_eq (hW : constantCoeff W ≠ 0) (b : Bool) {i k : ℕ}
    (h : S.head b i = S.head b k) : S.X i = S.X k := by
  cases b
  · exact X_eq_of_Bm_eq hW S h
  · exact X_eq_of_Bp_eq hW S h

end HeadSplit

/-- **`lem:neighbors`, both deviations nonzero.**  `S` is the mate and `S0` the source, with
spanning readings `a`, `a0` at the internal index `s` (the other reading is regular there).  The
end heads of the mate in its spanning reading are gauged padded inverses of one regular square, the
other end heads and all source end heads are regular, the paired edge contributions of the two
boards agree, and the two source end heads agree in the source's spanning reading.  Then
`X_k = X_1`. -/
theorem neighbors_both {W : K⟦X⟧} {M' : ℕ} (hW : constantCoeff W ≠ 0) (S S0 : HeadSplit w W M')
    (k s : ℕ) (a a0 : Bool)
    (hcommon : S.edgePair k s = S0.edgePair k s)
    {M Gl Gr Gl' Gr' L1 Lk : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {C1 I1 Ck Ik : Finset (Fin (w + 1))}
    (hL1 : IsPaddedInverse M L1 C1 I1) (hLk : IsPaddedInverse M Lk Ck Ik)
    (h1 : S.head a 1 = Gl * L1 * Gr) (hk : S.head a k = Gl * Lk * Gr)
    (hGl : Gl' * Gl = 1) (hGr : Gr * Gr' = 1)
    (rGl' : RegMat ι Gl') (rGr' : RegMat ι Gr') (rGl : RegMat ι Gl) (rGr : RegMat ι Gr)
    (rL1 : RegMat ι L1) (rLk : RegMat ι Lk) (rM : RegMat ι M)
    (hB1b : RegMat ι (S.head (!a) 1)) (hBkb : RegMat ι (S.head (!a) k))
    (hC1a : RegMat ι (S0.head a0 1)) (hCka : RegMat ι (S0.head a0 k))
    (hC1b : RegMat ι (S0.head (!a0) 1)) (hCkb : RegMat ι (S0.head (!a0) k))
    (hBsa : ∀ j, IsReg (ι (S.head a s j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0))
    (hBsb : ∀ j, IsReg (ι (S.head (!a) s j (Fin.last w))))
    (hCsa : ∀ j, IsReg (ι (S0.head a0 s j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : F) : LaurentSeries F) else 0))
    (hCsb : ∀ j, IsReg (ι (S0.head (!a0) s j (Fin.last w))))
    (hsrc : S0.head a0 1 = S0.head a0 k) :
    S.X k = S.X 1 := by
  rw [S.edgePair_eq k s a, S0.edgePair_eq k s a0] at hcommon
  exact (S.X_eq_of_head_eq hW a (heads_eq_of_common_edge hcommon hL1 hLk h1 hk hGl hGr rGl' rGr'
    rGl rGr rL1 rLk rM hB1b hBkb hC1a hCka hC1b hCkb hBsa hBsb hCsa hCsb hsrc)).symm

end SkewRestorationClock.Operators
