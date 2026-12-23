-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/ChainProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/ChainProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/ChainProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.ChainPerm
import SkewRibbonPeriod.Aligned.Conormal.CapCut

/-!
# The conormal chain on the Jacobi--Trudi matrix of a profile

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`,
`eq:ordered-conormal-chain`): "Fix one high component prime and retain every one of its `e` actual
occurrences `G_1, …, G_e`, in their original order. … The resulting proper matrix is upper block
triangular, with the unchanged diagonal blocks `G_i`."

`jtFun P` is the bordered Jacobi--Trudi matrix `(h_{ξ_a - ζ_b})` of a profile, extended by zero,
in the indexing of `Chain.win`: its full window is `s_P` (`win_jtFun_full`), and its proper matrix
`A = JT(ξ_{·+1}, ζ_·)` sits one row below its columns.  A connected block `s..e` of `A`
(`IsBlock`) is an occurrence at `(s + 1, e - s + 1)` in the sense of `Chain.win_step`: the rows
from `s + 1` see no column before `s` (`jtFun_zero_left`), and the rows from `e + 2` none before
`e + 1` (`jtFun_zero_below`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- The bordered Jacobi--Trudi matrix of a profile, extended by zero. -/
noncomputable def jtFun {n : ℕ} (P : Profile n) : ℕ → ℕ → Lambda := fun a b =>
  if h : a < n + 1 ∧ b < n + 1 then hh (P.xi ⟨a, h.1⟩ - P.zeta ⟨b, h.2⟩) else 0

/-- **The full window is the Schur function.** -/
theorem win_jtFun_full {n : ℕ} (P : Profile n) : Chain.win (jtFun P) 0 0 (n + 1) = P.schur := by
  rw [schur_eq_det_jtMatrix]
  unfold Chain.win
  congr 1
  ext i j
  simp only [Matrix.of_apply, zero_add, jtFun, jtMatrix]
  rw [dif_pos ⟨i.isLt, j.isLt⟩]

/-- The proper matrix as the shifted bordered matrix. -/
theorem jtFun_succ {n : ℕ} (P : Profile n) (i j : Fin n) :
    jtFun P (i + 1) j = jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) i j := by
  simp only [jtFun, jtMatrix, Matrix.of_apply, Function.comp_apply]
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

/-- **Rows from a separation see no earlier column.**  If the proper lists are separated at `k`,
then `jtFun P a b = 0` for `a ≥ k + 1` and `b < k`. -/
theorem jtFun_zero_of_sep {n : ℕ} (P : Profile n) {k : ℕ}
    (hsep : SeparatedAt (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) k) {a b : ℕ}
    (ha : k + 1 ≤ a) (hb : b < k) : jtFun P a b = 0 := by
  unfold jtFun
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hlt := hsep ⟨a - 1, by omega⟩ ⟨b, by omega⟩ (by simpa using hb) (by simp; omega)
    simp only [Function.comp_apply] at hlt
    have e1 : (Fin.succ ⟨a - 1, by omega⟩ : Fin (n + 1)) = ⟨a, h1⟩ := Fin.ext (by simp; omega)
    have e2 : (Fin.castSucc ⟨b, by omega⟩ : Fin (n + 1)) = ⟨b, h2⟩ := rfl
    rw [e1, e2] at hlt
    exact hh_of_neg (by omega)
  · rfl

/-- **A block is an occurrence: zeros to the left.** -/
theorem jtFun_zero_left {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {a b : ℕ}
    (ha : (s : ℕ) + 1 ≤ a) (hb' : b + 1 < (s : ℕ) + 1) : jtFun P a b = 0 :=
  jtFun_zero_of_sep P hb.top ha (by omega)

/-- **A block is an occurrence: zeros below.** -/
theorem jtFun_zero_below {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {a b : ℕ}
    (ha : (s : ℕ) + 1 + ((e : ℕ) - s + 1) ≤ a) (hb' : b + 1 < (s : ℕ) + 1 + ((e : ℕ) - s + 1)) :
    jtFun P a b = 0 := by
  have hle := hb.le
  by_cases hbe : b < (e : ℕ) + 1
  · exact jtFun_zero_of_sep P hb.bot (by omega) hbe
  · omega

end SkewRibbonPeriod
