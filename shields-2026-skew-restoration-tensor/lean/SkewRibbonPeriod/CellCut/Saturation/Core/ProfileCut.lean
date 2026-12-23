-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/ProfileCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/ProfileCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/ProfileCut.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.TransportSigned
import SkewRibbonPeriod.CellCut.Saturation.Core.GapCount

/-!
# The full-unit integral cut theorem for a connected profile

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`).

For a connected profile `C` of span `L + R` with `κ(C) = h_1^c`, the interior row inequalities,
`V_L Q_C = m Q_0` and `δ_L Q_C = α Q_0` with `Q_0` integral of top derivative `h_1^c`, the board
hypotheses of vertex saturation are derived from the profile (`profile_frame`, `gaps_zero_one`,
`profile_hessenberg`), and the conclusion `Q_0 = h_1^r Q_J` follows from the signed top statement
on the live cuts (`hsigned`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

open Classical in
theorem thm_cell_cut_profile {n : ℕ} (P : Profile n) (c : ℕ)
    (hκ : betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lam) ^ c)
    (hint : ∀ (a b : Fin n) (hb : (b : ℕ) = a + 1), P.g a + P.g b < P.r b.castSucc)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) (hspan : P.xi 0 = L + d + 1)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ P.xi P.zeta) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ P.xi P.zeta) = (α : ℚ) • Q₀)
    (hder : pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ = (X 1 : CompleteRing) ^ c)
    (r' : ℕ) (hsigned : ∀ t ∈ Finset.Ioc (endF (RetVal P.xi P.zeta (Nat.succ_pos n)) L : ℤ)
        (endG (RetVal P.xi P.zeta (Nat.succ_pos n)) d : ℤ), CutTopSigned L P.xi P.zeta t r')
    (hvars : ∀ k : ℕ+, (d + 1) < (k : ℕ) → degreeOf k Q₀ = 0)
    (r : ℕ) (hval1 : (X 1 : Lam) ^ r ∣ Q₀) (hval2 : ¬ (X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n' : ℕ) (J : Profile n'), Q₀ = (X 1 : Lam) ^ r * ((-1) ^ n' * J.schur) ∧
      pderiv (Nat.toPNat (d + 1) (by omega)) ((-1) ^ n' * J.schur) = (X 1 : Lam) ^ (c - r) ∧
      r ≤ c ∧ J.xi 0 - J.zeta (Fin.last n') = ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) := by
  obtain ⟨hY0, hXa, hYa, hr, hsp⟩ := profile_frame P
  have hcc := card_gapOne_eq P c hκ
  have hgap : ∀ j k : Fin (n + 1), k.val = j.val + 1 → P.xi k - P.zeta j = 0 ∨
      P.xi k - P.zeta j = 1 := by
    intro j k hjk
    have hj : (j : ℕ) < n := by have := k.isLt; omega
    have e1 : (⟨j, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
    have e2 : (⟨j, hj⟩ : Fin n).succ = k := Fin.ext (by simp [hjk])
    have := P.xi_succ_sub_zeta_castSucc ⟨j, hj⟩
    rw [e1, e2] at this
    rw [this]
    have hg := gaps_zero_one P c hκ ⟨j, hj⟩
    omega
  have hspan' : P.xi ⟨0, Nat.succ_pos n⟩ - P.zeta ⟨(n + 1) - 1, by omega⟩ = L + d + 1 := by
    rw [hsp, P.zeta_last]; simpa using hspan
  have hlast : n + 1 = 1 → ∀ i : Fin (n + 1), P.zeta i + 2 ≤ P.xi i := by
    intro h1 i
    have hn : n = 0 := by omega
    subst hn
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    have h0 : P.xi 0 = L + d + 1 := hspan
    have : P.zeta 0 = 0 := by simpa using P.zeta_last
    omega
  have := thm_cell_cut_signed hXa hYa hr
    (profile_hessenberg P hint) hgap hL hd hY0 hspan' hlast hm hQ₀ hV hδ (by rw [hcc]; exact hder)
    r' hsigned hvars r hval1 hval2
  rw [hcc] at this
  exact this

end SkewRibbonPeriod
