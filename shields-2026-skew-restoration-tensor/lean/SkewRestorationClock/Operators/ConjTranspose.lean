/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjTranspose.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.ConjProfile
import SkewRestorationClock.Operators.ConjYoung
import SkewGluing.TransposeSchur

/-!
# The conjugate profile is the antitranspose

`conjProfile P` (the sorted complements of the beta sets) has the beta lists of the antitranspose
`P.antitranspose = P.transpose.rotate` (`conjProfile_xi_eq`, `conjProfile_zeta_eq`), hence the same skew
Schur function (`conjProfile_schur`), which is `ι (P.schur)` (`schurInvolution_schur_antitranspose`).
In particular `PF.schur = PH.schur` gives `(conjProfile PF).schur = (conjProfile PH).schur`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset SkewGluing

variable {n : ℕ} (P : Profile n)

theorem lastCol_eq_conjN : P.lastCol = conjN P := by
  have h := P.lastCol_eq
  have h1 : (n : ℤ) < P.xi 0 := P.n_lt_xi_zero
  unfold conjN pSpan
  omega

theorem n_add_lastCol : n + P.lastCol + 1 = pSpan P := by
  have h := P.lastCol_eq
  have h1 : (n : ℤ) < P.xi 0 := P.n_lt_xi_zero
  unfold pSpan
  omega

theorem decEnum_congr {S : Finset ℕ} {k k' : ℕ} (h : S.card = k) (h' : S.card = k') (hk : k = k')
    (j : Fin k) (j' : Fin k') (hj : j.val = j'.val) : decEnum S h j = decEnum S h' j' := by
  subst hk
  have : j = j' := Fin.ext hj
  subst this
  rfl

theorem conjProfile_xi_eq (i : Fin (conjN P + 1)) :
    (conjProfile P).xi i = (P.antitranspose).xi ⟨i, by have := lastCol_eq_conjN P; omega⟩ := by
  have hm := n_add_lastCol P
  have hL := lastCol_eq_conjN P
  have hc : (range (pSpan P + 1) \ aSet P).card = pSpan P - n := by
    rw [compl_a_card]; unfold conjN; omega
  have key := decEnum_compl_eq (n := n) (m := pSpan P) (by omega) P.mu (fun k => P.zeta k)
    (aSet P) rfl (fun k => P.zeta_nonneg k)
    (fun k => by
      have h1 := P.rowLen_mu k
      have h2 := P.zeta_nonneg k
      have : (P.mu.rowLen k : ℤ) = ((P.zeta k + k).toNat : ℤ) := by rw [h1]
      rw [this]; exact Int.toNat_of_nonneg (by omega))
    (aSet_sub P) (aSet_card P) (fun c hc => by have := P.mu_colLen_le c hc; omega) hc
    ⟨i, by unfold conjN at *; omega⟩
  rw [conjProfile_xi, decEnum_congr (compl_a_card P) hc (by unfold conjN; omega) i ⟨i, by unfold conjN at *; omega⟩ rfl, key]
  rw [Profile.antitranspose, Profile.xi_rotate, Profile.xi_transpose, Profile.zeta_transpose]
  simp only [Fin.val_rev, Fin.val_zero, add_zero, Fin.val_mk]
  rw [P.lam_colLen_n]
  have e : n + (P.lastCol + 1 - ((i : ℕ) + 1)) = pSpan P - 1 - i := by
    have := i.2; unfold conjN at *; omega
  rw [e]
  have hi := i.2
  unfold conjN at hi
  have : ((P.lastCol + 1 - ((i : ℕ) + 1) : ℕ) : ℤ) = (P.lastCol : ℤ) - i := by omega
  rw [this]
  push_cast
  have : (pSpan P : ℤ) = n + P.lastCol + 1 := by omega
  rw [this]
  ring


theorem lam_colLen_le (c : ℕ) : P.lam.colLen c ≤ n + 1 := by
  by_contra h
  have h1 : (n + 1, c) ∈ P.lam := (P.mem_lam_iff_lt_colLen (n + 1) c).mpr (by omega)
  have := ((P.mem_lam _ _).mp h1).1
  omega

theorem conjProfile_zeta_eq (i : Fin (conjN P + 1)) :
    (conjProfile P).zeta i = (P.antitranspose).zeta ⟨i, by have := lastCol_eq_conjN P; omega⟩ := by
  have hm := n_add_lastCol P
  have hL := lastCol_eq_conjN P
  have hc : (range (pSpan P + 1) \ bSet P).card = pSpan P - n := by
    rw [compl_b_card]; unfold conjN; omega
  have key := decEnum_compl_eq (n := n) (m := pSpan P) (by omega) P.lam (fun k => P.xi k)
    (bSet P) rfl (fun k => (P.xi_pos k).le)
    (fun k => by
      have h1 := P.rowLen_lam k
      have h2 := P.xi_pos k
      have : (P.lam.rowLen k : ℤ) = ((P.xi k + k).toNat : ℤ) := by rw [h1]
      rw [this]; exact Int.toNat_of_nonneg (by omega))
    (bSet_sub P) (bSet_card P) (fun c _ => lam_colLen_le P c) hc
    ⟨i, by unfold conjN at *; omega⟩
  rw [conjProfile_zeta, decEnum_congr (compl_b_card P) hc (by unfold conjN; omega) i
    ⟨i, by unfold conjN at *; omega⟩ rfl, key]
  rw [Profile.antitranspose, Profile.zeta_rotate, Profile.xi_transpose, Profile.xi_transpose]
  simp only [Fin.val_rev, Fin.val_zero, add_zero, Fin.val_mk]
  rw [P.lam_colLen_n]
  have e : n + (P.lastCol + 1 - ((i : ℕ) + 1)) = pSpan P - 1 - i := by
    have := i.2; unfold conjN at *; omega
  rw [e]
  have hi := i.2
  unfold conjN at hi
  have : ((P.lastCol + 1 - ((i : ℕ) + 1) : ℕ) : ℤ) = (P.lastCol : ℤ) - i := by omega
  rw [this]
  push_cast
  have : (pSpan P : ℤ) = n + P.lastCol + 1 := by omega
  rw [this]
  ring

theorem schur_eq_of_lists {n n' : ℕ} (P : Profile n) (Q : Profile n') (h : n = n')
    (hx : ∀ (i : ℕ) (h1 : i < n + 1) (h2 : i < n' + 1), P.xi ⟨i, h1⟩ = Q.xi ⟨i, h2⟩)
    (hz : ∀ (i : ℕ) (h1 : i < n + 1) (h2 : i < n' + 1), P.zeta ⟨i, h1⟩ = Q.zeta ⟨i, h2⟩) :
    P.schur = Q.schur := by
  subst h
  have hxi : P.xi = Q.xi := funext fun i => hx i i.2 i.2
  have hze : P.zeta = Q.zeta := funext fun i => hz i i.2 i.2
  simp only [Profile.schur, hxi, hze]

/-- **The conjugate profile has the Schur function of the antitranspose, `ι (s_P)`.** -/
theorem conjProfile_schur : (conjProfile P).schur = SkewGluing.schurInvolution P.schur := by
  rw [schurInvolution_schur_antitranspose]
  refine schur_eq_of_lists _ _ (lastCol_eq_conjN P).symm (fun i h1 h2 => ?_) (fun i h1 h2 => ?_)
  · exact conjProfile_xi_eq P ⟨i, h1⟩
  · exact conjProfile_zeta_eq P ⟨i, h1⟩


/-- **Equal Schur functions have equal conjugate Schur functions.** -/
theorem conjProfile_schur_eq {n' : ℕ} {Q : Profile n'} (h : P.schur = Q.schur) :
    (conjProfile P).schur = (conjProfile Q).schur := by
  rw [conjProfile_schur, conjProfile_schur, h]

end SkewRestorationClock.Operators
