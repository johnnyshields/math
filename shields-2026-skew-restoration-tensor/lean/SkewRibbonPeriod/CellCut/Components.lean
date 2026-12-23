-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Components.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Components.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Components.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BlockSplit
import SkewGluing.Irreducibility

/-!
# Components of a board determinant

Supports the factorization of a strip remainder by connected components in
`shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper interior"
(`app:cell-cut`, `thm:cell-cut`).

For strictly decreasing beta lists `ξ, ζ` with `ζ_i ≤ ξ_i`, the board determinant is a product of
skew Schur functions of connected profiles: cut where `ξ_a < ζ_{a-1}`, and read an uncut block
(translated to `ζ_last = 0`) as a profile.  Empty rows (`ξ_i = ζ_i`) contribute `h_0 = 1`.  Each
factor has span at most any common bound of the entries `ξ_i - ζ_j`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing

/-- An uncut block with a nonempty last row is the Schur function of a connected profile with the
same span. -/
theorem boardDet_connected {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hcut : ∀ j : Fin n, ζ j.castSucc ≤ ξ j.succ)
    (hlast : ζ (Fin.last n) < ξ (Fin.last n)) :
    ∃ P : Profile n, boardDet ξ ζ = P.schur ∧
      P.xi 0 - P.zeta (Fin.last n) = ξ 0 - ζ (Fin.last n) := by
  let B : Profile.BetaPair n :=
    { xi := fun i => ξ i - ζ (Fin.last n)
      zeta := fun i => ζ i - ζ (Fin.last n)
      xi_strictAnti := fun i j hij => by have := hξ hij; dsimp only; omega
      zeta_strictAnti := fun i j hij => by have := hζ hij; dsimp only; omega
      zeta_last := by simp
      zeta_le_xi_succ := fun j => by have := hcut j; omega
      xi_last_pos := by omega }
  refine ⟨Profile.ofBetaPair B, ?_, ?_⟩
  · have h := congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv B)
    have h2 := congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv B)
    simp only [Profile.equivBetaPair, Equiv.coe_fn_mk, Profile.toBetaPair] at h h2
    unfold boardDet boardMat Profile.schur
    simp only [hh_eq_complete]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    rw [h, h2]
    congr 1
    simp only [B]; ring_nf
  · have h := congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv B)
    have h2 := congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv B)
    simp only [Profile.equivBetaPair, Equiv.coe_fn_mk, Profile.toBetaPair] at h h2
    rw [h, h2]
    simp [B]

/-- **Components of a board determinant**: for strictly decreasing beta lists with `ζ_i ≤ ξ_i`,
the determinant is a product of Schur functions of connected profiles, each of span at most any
bound `B` of the entries `ξ_i - ζ_j`. -/
theorem boardDet_components (B : ℤ) : ∀ (k : ℕ) (ξ ζ : Fin k → ℤ), StrictAnti ξ → StrictAnti ζ →
    (∀ i, ζ i ≤ ξ i) → (∀ i j, ξ i - ζ j ≤ B) →
    ∃ l : List (Σ n, Profile n), boardDet ξ ζ = (l.map fun p => p.2.schur).prod ∧
      ∀ p ∈ l, p.2.xi 0 - p.2.zeta (Fin.last p.1) ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ξ ζ hξ hζ hnn hB
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨[], by simp [boardDet], by simp⟩
  by_cases hc : ∃ a : ℕ, ∃ (h1 : 0 < a) (h2 : a < k), ξ ⟨a, h2⟩ < ζ ⟨a - 1, by omega⟩
  · obtain ⟨a, h1, h2, hcut⟩ := hc
    obtain ⟨b, rfl⟩ : ∃ b, k = a + b := ⟨k - a, by omega⟩
    have hcut' : ∀ (i : Fin a) (j : Fin b), ξ (Fin.natAdd a j) < ζ (Fin.castAdd b i) := by
      intro i j
      have e1 : ξ (Fin.natAdd a j) ≤ ξ ⟨a, h2⟩ := hξ.antitone (by
        rw [Fin.le_def]; simp)
      have e2 : ζ ⟨a - 1, by omega⟩ ≤ ζ (Fin.castAdd b i) := hζ.antitone (by
        rw [Fin.le_def]; simp; omega)
      omega
    obtain ⟨l1, hl1, hs1⟩ := ih a (by omega) (fun i => ξ (Fin.castAdd b i))
      (fun i => ζ (Fin.castAdd b i))
      (fun i j hij => hξ (by rw [Fin.lt_def] at hij ⊢; simpa using hij))
      (fun i j hij => hζ (by rw [Fin.lt_def] at hij ⊢; simpa using hij))
      (fun i => hnn _) (fun i j => hB _ _)
    obtain ⟨l2, hl2, hs2⟩ := ih b (by omega) (fun i => ξ (Fin.natAdd a i))
      (fun i => ζ (Fin.natAdd a i))
      (fun i j hij => hξ (by rw [Fin.lt_def] at hij ⊢; simpa using hij))
      (fun i j hij => hζ (by rw [Fin.lt_def] at hij ⊢; simpa using hij))
      (fun i => hnn _) (fun i j => hB _ _)
    refine ⟨l1 ++ l2, ?_, ?_⟩
    · rw [boardDet_split ξ ζ hξ.antitone hζ.antitone hcut', hl1, hl2, List.map_append,
        List.prod_append]
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hs1 p h
      · exact hs2 p h
  · push_neg at hc
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hcut : ∀ j : Fin n, ζ j.castSucc ≤ ξ j.succ := by
      intro j
      have := hc (j.val + 1) (by omega) (by have := j.isLt; omega)
      exact this
    by_cases hl : ζ (Fin.last n) < ξ (Fin.last n)
    · obtain ⟨P, hP, hspan⟩ := boardDet_connected ξ ζ hξ hζ hcut hl
      refine ⟨[⟨n, P⟩], by simp [hP], ?_⟩
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      simp only
      rw [hspan]
      exact hB _ _
    · have hn : n = 0 := by
        by_contra hn
        have hn' : 0 < n := by omega
        have := hcut ⟨n - 1, by omega⟩
        have h2 : ζ (Fin.last n) < ζ (Fin.castSucc ⟨n - 1, by omega⟩) :=
          hζ (by rw [Fin.lt_def]; simp; omega)
        have h3 : (Fin.succ ⟨n - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
          ext; simp; omega
        rw [h3] at this
        have := hnn (Fin.last n)
        omega
      subst hn
      have : ξ 0 = ζ 0 := le_antisymm (by simpa using not_lt.mp hl) (hnn 0)
      refine ⟨[], ?_, by simp⟩
      simp [boardDet, boardMat, this]

end SkewRibbonPeriod
