/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LastHead.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LastHeadAlg
import SkewRestorationClock.Domino.HorizonPeriodSum
import SkewRestorationClock.Domino.HeadDef

/-!
# The strip signals on a balanced head, from the head lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "the true solution also solves the neutral equations.  The
earlier part already agrees, and the cut weak head solve is unique."

`LastHeadLists x S` states, for a strip `S` of finite span `m ≥ 2p + x`: the selected columns of the
finite proper inverse at the positions `2p + c`, `c ≤ x`, have phase `c` in the neutral list `C`;
the prohibited rows `2p + i`, `i ≤ x`, include those of the neutral list `I`; and the neutral lists
have a cut after `x` (`cnt I x = cnt C x`).  `signals_of_lastHead` derives the signals through degree
`2p + x` from these lists (`third_level`; the weak head block is injective, `block_inj`).

These lists do not hold at `x = w` when the neutral phase `w` is a prohibited output
(`w ∈ I`): the row `2p + w` is the deleted row `m` of the proper square.  Indeed
`SignalsThrough (2p + w + 1)` would give `coeff m (𝓗 U) = a * coeff m (𝓗 û) = 0` (the cyclic side
vanishes at `w ∈ I` by `cycSig_vanish`), whereas `coeff m (𝓗 U) = [z^m] V_B` is the monic `χ_B`,
which is nonzero over the free letter field.  So the signals do not agree through degree `2p + w` in that case; the paper's argument at the
top degree compares the cyclic products at the root of `χ` and their logarithmic derivatives in
`h_m`.

`last_head_disc` (`LastHeadAlg`) gives the discrepancy exactly: with `w ∈ I`, a cut after `w`, and the
finite rows `2p + i`, `i < w`, present, `U - a û = [z^{2p+w}] 𝓗 U · L(·, w)` at the positions
`2p + c`, `c ≤ w`, where `L` is the neutral inverse at `t = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem mulVec_L_mem {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {M L : Matrix n n R} {C I : Finset n} (h : IsPaddedInverse M L C I) {i : n} (hi : i ∈ I)
    (g : n → R) : (M *ᵥ (L *ᵥ g)) i = g i := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · rw [h.mul_apply_right, h.right i hi i hi, if_pos rfl, one_mul]
  · intro i' _ hne
    by_cases hi' : i' ∈ I
    · rw [h.mul_apply_right, h.right i hi i' hi', if_neg (fun e => hne e.symm), zero_mul]
    · rw [h.mul_apply_right]
      have : ∑ c ∈ C, M i c * L c i' = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [h.col_eq_zero c i' hi', mul_zero]
      rw [this, zero_mul]
  · intro h'; exact absurd (mem_univ _) h'

/-- The cyclic signal vanishes at the phases `c ∉ C` on every level but the seat's. -/
theorem cycSig_supp {K : Type*} [Field K] {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C I) (s : Fin p) {c : Fin p}
    (hc : c ∉ C) {j : ℕ} (hj : 0 < j) : coeff (j * p + c) (cycSig L H s) = 0 := by
  have h := congrFun (phaseVec_cycSig L H s) c
  have hL0 : (L *ᵥ (phaseMat p H *ᵥ phaseVec p (X ^ (s : ℕ) : K⟦X⟧))) c = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [hL.row_eq_zero c hc i, zero_mul]
  simp only [Pi.sub_apply, hL0, sub_zero] at h
  have h2 := congrArg (coeff j) h
  simp only [phaseVec, coeff_phase, coeff_X_pow] at h2
  rw [h2]
  have := s.2
  rw [if_neg]
  intro e
  have : p ≤ j * p := Nat.le_mul_of_pos_left p hj
  omega

/-- `H û` vanishes at the prohibited phases of the cyclic signal. -/
theorem cycSig_vanish {K : Type*} [Field K] {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C I) (s : Fin p) {i : Fin p}
    (hi : i ∈ I) (j : ℕ) : coeff (j * p + i) (H * cycSig L H s) = 0 := by
  have h1 : phase p (H * cycSig L H s) i =
      (phaseMat p H *ᵥ phaseVec p (cycSig L H s)) i := by
    rw [← phaseVec_mul]; rfl
  rw [phaseVec_cycSig, Matrix.mulVec_sub, Pi.sub_apply, mulVec_L_mem hL hi, sub_self] at h1
  have := congrArg (coeff j) h1
  rw [coeff_phase] at this
  simpa using this

theorem cycSigOut_supp {K : Type*} [Field K] {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C I) (r : Fin p) {c : Fin p}
    (hc : c ∉ C) (j : ℕ) : coeff (j * p + c) (cycSigOut L r) = 0 := by
  have h := congrFun (phaseVec_cycSigOut L r) c
  have hL0 : (L *ᵥ (Pi.single r (1 : K⟦X⟧))) c = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [hL.row_eq_zero c hc i, zero_mul]
  rw [hL0] at h
  have h2 := congrArg (coeff j) h
  simp only [phaseVec, coeff_phase] at h2
  simpa using h2

theorem cycSigOut_vanish {K : Type*} [Field K] {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C I) (r : Fin p) {i : Fin p}
    (hi : i ∈ I) {j : ℕ} (hj : 0 < j) : coeff (j * p + i) (H * cycSigOut L r) = 0 := by
  have h1 : phase p (H * cycSigOut L r) i =
      (phaseMat p H *ᵥ phaseVec p (cycSigOut L r)) i := by
    rw [← phaseVec_mul]; rfl
  rw [phaseVec_cycSigOut, mulVec_L_mem hL hi] at h1
  have := congrArg (coeff j) h1
  rw [coeff_phase] at this
  rw [this]
  by_cases hir : i = r
  · subst hir; simp [Pi.single_apply, coeff_one, hj.ne']
  · simp [Pi.single_apply, hir]

/-- **A balanced head, abstractly**: the finite signal `U = 1 - L_f 𝓗` is `a` times the cyclic signal
through degree `2p + w` when the head lists have a cut after `w`. -/
theorem last_head_core (hp : 0 < p) {w : ℕ} (hw : w < p) {m : ℕ}
    {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {Cf If : Finset (Fin (m + 1))}
    (hLf : IsPaddedInverse (mulMat m jtSeries) Lf Cf If) (h0 : (0 : Fin (m + 1)) ∉ Cf)
    (hm : 2 * p + w ≤ m) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {û : LambdaField⟦X⟧} {a : LambdaField}
    (hUû : ∀ n, n < 2 * p → coeff n (unitU m Lf jtSeries) = a * coeff n û)
    (hûs : ∀ c : Fin p, c ∉ C → coeff (2 * p + c) û = 0)
    (hûv : ∀ i ∈ I, (i : ℕ) ≤ w → coeff (2 * p + i) (jtSeries * û) = 0)
    (hCf2 : ∀ k : Fin (m + 1), 2 * p ≤ (k : ℕ) → (k : ℕ) ≤ 2 * p + w → k ∈ Cf →
      ∃ c ∈ C, (c : ℕ) = k % p)
    (hIf2 : ∀ i ∈ I, (i : ℕ) ≤ w → ∃ k ∈ If, (k : ℕ) = 2 * p + i)
    (hcut : cnt I w = cnt C w) :
    ∀ n, n < 2 * p + w + 1 → coeff n (unitU m Lf jtSeries) = a * coeff n û := by
  have hS := isStripSignal_smul_unitU hLf h0 (a := (1 : LambdaField)) one_ne_zero
  simp only [map_one, one_mul] at hS
  intro n hn
  by_cases hn2 : n < 2 * p
  · exact hUû n hn2
  · have hc : n - 2 * p ≤ w := by omega
    have hcp : n - 2 * p < p := by omega
    have hUs : ∀ c : Fin p, (c : ℕ) ≤ w → c ∉ C → coeff (2 * p + c) (unitU m Lf jtSeries) = 0 := by
      intro c hcw hcC
      have hk : 2 * p + (c : ℕ) < m + 1 := by omega
      by_cases hkC : (⟨2 * p + c, hk⟩ : Fin (m + 1)) ∈ Cf
      · obtain ⟨c', hc', hcc⟩ := hCf2 ⟨2 * p + c, hk⟩ (by simp) (by simp; omega) hkC
        exfalso
        apply hcC
        have : (c' : ℕ) = c := by
          rw [hcc]; simp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]
        rwa [← Fin.ext this]
      · exact hS.supp ⟨2 * p + c, hk⟩ (by
          intro h; have := congrArg Fin.val h; simp at this; omega) hkC
    have hUv : ∀ i ∈ I, (i : ℕ) ≤ w → coeff (2 * p + i) (jtSeries * unitU m Lf jtSeries) = 0 := by
      intro i hi hiw
      obtain ⟨k, hk, hkv⟩ := hIf2 i hi hiw
      have := hS.vanish k hk
      rwa [hkv] at this
    have hL' : IsPaddedInverse (toep p (jtSeries : LambdaField⟦X⟧)) (constM L) C I :=
      SkewRestorationClock.Domino.IsPaddedInverse.constM hL
    have key := third_level hp hL' hcut hUû hUs hûs hUv hûv ⟨n - 2 * p, hcp⟩ hc
    have hn' : 2 * p + (n - 2 * p) = n := by omega
    simpa [hn'] using key

/-- **The head lists of a strip**: for `c ≤ x` the selected columns of the finite proper
inverse at the positions `2p + c` have phase in the neutral list `C`; the prohibited rows `2p + i`,
`i ≤ x`, include those of the neutral list `I`; and the neutral lists have a cut after `x`. -/
def LastHeadLists (x : ℕ) : AnyStrip LambdaField p jtSeries → Prop
  | .inp S => 2 * p + x ≤ S.m ∧
      (∀ k : Fin (S.m + 1), 2 * p ≤ (k : ℕ) → (k : ℕ) ≤ 2 * p + x → k ∈ S.Cf →
        ∃ c ∈ S.C, (c : ℕ) = k % p) ∧
      (∀ i ∈ S.I, (i : ℕ) ≤ x → ∃ k ∈ S.If, (k : ℕ) = 2 * p + i) ∧ cnt S.I x = cnt S.C x
  | .out S => 2 * p + x ≤ S.m ∧
      (∀ k : Fin (S.m + 1), 2 * p ≤ (k : ℕ) → (k : ℕ) ≤ 2 * p + x → k ∈ S.Cf →
        ∃ c ∈ S.C, (c : ℕ) = k % p) ∧
      (∀ i ∈ S.I, (i : ℕ) ≤ x → ∃ k ∈ S.If, (k : ℕ) = 2 * p + i) ∧ cnt S.I x = cnt S.C x

/-- **The strip signals through degree `2p + w`** from the head lists with `x = w`. -/
theorem signals_of_lastHead (hp : 0 < p) {w : ℕ} (hw : w < p) (S : AnyStrip LambdaField p jtSeries)
    (h : LastHeadLists w S) : ∀ n, n < 2 * p + w + 1 → coeff n S.U = S.a * coeff n S.û := by
  cases S with
  | inp S =>
    obtain ⟨hm, h1, h2, h3⟩ := h
    exact last_head_core hp hw S.hLf S.h0 hm S.hL (S.U_eq hp)
      (fun c hc => cycSig_supp S.hL S.s hc (j := 2) (by norm_num))
      (fun i hi _ => cycSig_vanish S.hL S.s hi 2) h1 h2 h3
  | out S =>
    obtain ⟨hm, h1, h2, h3⟩ := h
    exact last_head_core hp hw S.hLf S.h0 hm S.hL (S.U_eq hp)
      (fun c hc => cycSigOut_supp S.hL S.r hc 2)
      (fun i hi _ => cycSigOut_vanish S.hL S.r hi (j := 2) (by norm_num)) h1 h2 h3

/-- **The discrepancy of the strip signals on the head `[2p, 2p + w]`**:
`U - a û = [z^{2p+w}](𝓗 U) · L(·, w)` where `L` is the neutral inverse at `t = 0`. -/
theorem anyStrip_disc (hp : 0 < p) {w : ℕ} (hw : w < p) (S : AnyStrip LambdaField p jtSeries)
    (h : HeadData w S) (c : Fin p) (hc : (c : ℕ) ≤ w) :
    coeff (2 * p + c) S.U - S.a * coeff (2 * p + c) S.û =
      coeff (2 * p + w) (jtSeries * S.U) * constM S.L c ⟨w, hw⟩ := by
  have core : ∀ {m : ℕ} {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
      {Cf If : Finset (Fin (m + 1))} (hLf : IsPaddedInverse (mulMat m jtSeries) Lf Cf If)
      (h0 : (0 : Fin (m + 1)) ∉ Cf) (hm : 2 * p + w ≤ m)
      {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
      (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) {û : LambdaField⟦X⟧} {a : LambdaField}
      (hUû : ∀ n, n < 2 * p → coeff n (unitU m Lf jtSeries) = a * coeff n û)
      (hûs : ∀ c : Fin p, c ∉ C → coeff (2 * p + c) û = 0)
      (hûv : ∀ i ∈ I, (i : ℕ) ≤ w → coeff (2 * p + i) (jtSeries * û) = 0)
      (hCf2 : ∀ k : Fin (m + 1), 2 * p ≤ (k : ℕ) → (k : ℕ) ≤ 2 * p + w → k ∈ Cf →
        ∃ c ∈ C, (c : ℕ) = k % p)
      (hIf2 : ∀ i ∈ I, (i : ℕ) < w → ∃ k ∈ If, (k : ℕ) = 2 * p + i)
      (hcut : cnt I w = cnt C w),
      coeff (2 * p + c) (unitU m Lf jtSeries) - a * coeff (2 * p + c) û =
        coeff (2 * p + w) (jtSeries * unitU m Lf jtSeries) * constM L c ⟨w, hw⟩ := by
    intro m Lf Cf If hLf h0 hm L C I hL û a hUû hûs hûv hCf2 hIf2 hcut
    have hS := isStripSignal_smul_unitU hLf h0 (a := (1 : LambdaField)) one_ne_zero
    simp only [map_one, one_mul] at hS
    have hUs : ∀ c : Fin p, (c : ℕ) ≤ w → c ∉ C →
        coeff (2 * p + c) (unitU m Lf jtSeries) = 0 := by
      intro c hcw hcC
      have hk : 2 * p + (c : ℕ) < m + 1 := by omega
      by_cases hkC : (⟨2 * p + c, hk⟩ : Fin (m + 1)) ∈ Cf
      · obtain ⟨c', hc', hcc⟩ := hCf2 ⟨2 * p + c, hk⟩ (by simp) (by simp; omega) hkC
        exfalso
        apply hcC
        have : (c' : ℕ) = c := by
          rw [hcc]; simp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]
        rwa [← Fin.ext this]
      · exact hS.supp ⟨2 * p + c, hk⟩ (by
          intro h; have := congrArg Fin.val h; simp at this; omega) hkC
    have hUv : ∀ i ∈ I, (i : ℕ) < w →
        coeff (2 * p + i) (jtSeries * unitU m Lf jtSeries) = 0 := by
      intro i hi hiw
      obtain ⟨k, hk, hkv⟩ := hIf2 i hi hiw
      have := hS.vanish k hk
      rwa [hkv] at this
    have hL' : IsPaddedInverse (toep p (jtSeries : LambdaField⟦X⟧)) (constM L) C I :=
      SkewRestorationClock.Domino.IsPaddedInverse.constM hL
    exact last_head_disc hp hL' hw hcut hUû hUs hûs hUv hûv c hc
  cases S with
  | inp S =>
    obtain ⟨hm, h1, h2, h3⟩ := h
    exact core S.hLf S.h0 hm S.hL (S.U_eq hp)
      (fun c hc => cycSig_supp S.hL S.s hc (j := 2) (by norm_num))
      (fun i hi _ => cycSig_vanish S.hL S.s hi 2) h1 h2 h3
  | out S =>
    obtain ⟨hm, h1, h2, h3⟩ := h
    exact core S.hLf S.h0 hm S.hL (S.U_eq hp)
      (fun c hc => cycSigOut_supp S.hL S.r hc 2)
      (fun i hi _ => cycSigOut_vanish S.hL S.r hi (j := 2) (by norm_num)) h1 h2 h3

end SkewRestorationClock.Domino
