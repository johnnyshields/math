-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/CellCutTheorem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/CellCutTheorem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/CellCutTheorem.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.ProfileCut
import SkewRibbonPeriod.CellCut.Saturation.Transport.ShavedSigned

/-!
# The full-unit integral cut theorem

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), with the signed top statement of the live cuts
(`eq:all-cut-sign`) proved rather than assumed.

On the live window `f < t ≤ g`, the retained-label matching of `board_live` makes the gap-one
lower betas `L`-periodic on `0 < u < d`, so the window count `r'` of `shavedTopSigned` is the same
at every live cut (`gCount_window`), and `cutTopSigned_of_shaved` gives `CutTopSigned` with that
common `r'` (`signed_live`).  `thm_cell_cut_signed` and `thm_cell_cut_profile` then hold without
their signed-top hypothesis (`thm_cell_cut_board`, `thm_cell_cut_full`).  The `_int` forms take
the paper's `m ∈ ℤ ∖ {0}`; the top gate forces `m > 0` (`board_m_nonneg`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

open Classical in
/-- **The signed top statement on every live cut**, with the common sign exponent the number of
gap-one lower betas in the window `[d, L + d - 1]`. -/
theorem signed_live_count {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hspan : X ⟨0, hs⟩ - Y ⟨s - 1, by omega⟩ = L + d + 1)
    (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card) :
    ∀ t ∈ Finset.Ioc (endF (RetVal X Y hs) L : ℤ) (endG (RetVal X Y hs) d : ℤ),
      CutTopSigned L X Y t (gCount (BoardG X Y) d ((L : ℤ) + d - 1)) := by
  obtain ⟨⟨-, hint⟩, hfg, hgR, -⟩ :=
    board_live hs hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder
  have hX0 : X ⟨0, hs⟩ = L + d + 1 := by omega
  have h2X : 2 ≤ X ⟨0, hs⟩ := by omega
  have hGR : ∀ v, v ≠ 0 → (BoardG X Y v ↔ RetVal X Y hs v) := by
    intro v hv
    rw [retVal_iff hs v, hY0]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact absurd h.symm hv
      · exact h
  have hper : ∀ u : ℤ, 0 < u → u < d → (BoardG X Y u ↔ BoardG X Y (u + L)) := by
    intro u h1 h2
    rw [hGR u (by omega), hGR (u + L) (by omega)]
    exact hint u h1 h2
  have h0 : ¬ BoardG X Y 0 := by
    rintro ⟨j, hj, hv⟩
    have := Y_pos_of_lt hs hY hY0 (gapOne_lt hj)
    omega
  have htop : ¬ BoardG X Y ((L : ℤ) + d) := by
    intro h
    have := retVal_range hs hX hY hY0 h2X ((hGR _ (by omega)).mp h)
    omega
  have hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L := by
    intro a b hab
    rcases hg b a hab.symm with h | h <;> omega
  intro t ht
  rw [Finset.mem_Ioc] at ht
  have hf : BoardG X Y L → 2 ≤ t := by
    intro h
    have hR := (hGR _ (by omega)).mp h
    have : endF (RetVal X Y hs) L = 1 := by simp [endF, hR]
    omega
  have hgd : t = d + 1 → ¬ BoardG X Y d := by
    intro htd h
    have hR := (hGR _ (by omega)).mp h
    have : endG (RetVal X Y hs) d = d := by simp [endG, hR]
    omega
  have hF : (0 : ℤ) ≤ endF (RetVal X Y hs) L := by positivity
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ d + 1 := by omega
  have hwin := gCount_window hL hper htop hgd ht1 ht2
  rw [← hwin]
  apply cutTopSigned_of_shaved (by omega) X Y t hX.antitone hY.antitone hH hgap
  intro d' ρ γ hρ hγ hd' hρr hγr
  exact shavedTopSigned hX hY hr hH hg hL hs (by omega) (by rw [hY0]; omega)
    (frame_down hper htop hf ht1 ht2) (frame_up hper h0 hgd ht1 ht2) hρ hγ hd' hρr hγr

open Classical in
/-- **The signed top statement on every live cut**, with one common sign exponent. -/
theorem signed_live {s : ℕ} {X Y : Fin s → ℤ} (hs : 1 ≤ s) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hspan : X ⟨0, hs⟩ - Y ⟨s - 1, by omega⟩ = L + d + 1)
    (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card) :
    ∃ r' : ℕ, ∀ t ∈ Finset.Ioc (endF (RetVal X Y hs) L : ℤ) (endG (RetVal X Y hs) d : ℤ),
      CutTopSigned L X Y t r' :=
  ⟨_, signed_live_count hs hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder⟩

open Classical in
/-- **`thm:cell-cut` on a board.** -/
theorem thm_cell_cut_board {m' : ℕ} {X Y : Fin (m' + 1) → ℤ} (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin (m' + 1), j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin (m' + 1), k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨m', Nat.lt_succ_self m'⟩ = 0)
    (hspan : X ⟨0, Nat.succ_pos m'⟩ - Y ⟨(m' + 1) - 1, by omega⟩ = L + d + 1)
    (hlast : m' + 1 = 1 → ∀ i : Fin (m' + 1), Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
    (hvars : ∀ k : ℕ+, (d + 1) < (k : ℕ) → MvPolynomial.degreeOf k Q₀ = 0)
    (r : ℕ) (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : SkewGluing.Profile n),
      Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
      MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) ((-1) ^ n * J.schur) =
        (MvPolynomial.X 1 : Lam) ^ ((gapOne X Y).card - r) ∧ r ≤ (gapOne X Y).card ∧
      J.xi 0 - J.zeta (Fin.last n) = ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) := by
  have hs : 1 ≤ m' + 1 := Nat.succ_pos m'
  have hY0' : Y ⟨(m' + 1) - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0 := by simpa using hY0
  obtain ⟨r', hsigned⟩ := signed_live hs hX hY hr hH hg hL hd hY0' hspan hlast hm hQ₀ hV hδ hder
  exact thm_cell_cut_signed hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder r' hsigned
    hvars r hval1 hval2

open Classical in
/-- **`thm:cell-cut`** (Full-unit integral cut theorem) for a connected profile. -/
theorem thm_cell_cut_full {n : ℕ} (P : Profile n) (c : ℕ)
    (hκ : betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lam) ^ c)
    (hint : ∀ (a b : Fin n) (_ : (b : ℕ) = a + 1), P.g a + P.g b < P.r b.castSucc)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) (hspan : P.xi 0 = L + d + 1)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ P.xi P.zeta) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ P.xi P.zeta) = (α : ℚ) • Q₀)
    (hder : pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ = (X 1 : CompleteRing) ^ c)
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
  have := thm_cell_cut_board hXa hYa hr (profile_hessenberg P hint) hgap hL hd hY0 hspan' hlast hm
    hQ₀ hV hδ (by rw [hcc]; exact hder) hvars r hval1 hval2
  rw [hcc] at this
  exact this

open Classical in
/-- **`thm:cell-cut` on a board, with `m ∈ ℤ ∖ {0}`.**  The top gate forces `m > 0`
(`board_m_nonneg`). -/
theorem thm_cell_cut_board_int {m' : ℕ} {X Y : Fin (m' + 1) → ℤ} (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin (m' + 1), j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin (m' + 1), k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨m', Nat.lt_succ_self m'⟩ = 0)
    (hspan : X ⟨0, Nat.succ_pos m'⟩ - Y ⟨(m' + 1) - 1, by omega⟩ = L + d + 1)
    (hlast : m' + 1 = 1 → ∀ i : Fin (m' + 1), Y i + 2 ≤ X i)
    {m : ℤ} (hm : m ≠ 0) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
    (hvars : ∀ k : ℕ+, (d + 1) < (k : ℕ) → MvPolynomial.degreeOf k Q₀ = 0)
    (r : ℕ) (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : SkewGluing.Profile n),
      Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
      MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) ((-1) ^ n * J.schur) =
        (MvPolynomial.X 1 : Lam) ^ ((gapOne X Y).card - r) ∧ r ≤ (gapOne X Y).card ∧
      J.xi 0 - J.zeta (Fin.last n) = ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) := by
  have hs : 1 ≤ m' + 1 := Nat.succ_pos m'
  have hY0' : Y ⟨(m' + 1) - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0 := by simpa using hY0
  have h0 := board_m_nonneg hs hX hY hr hH hg hL hd hspan hY0' hlast hV hder
  have hmN : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  exact thm_cell_cut_board hX hY hr hH hg hL hd hY0 hspan hlast (m := m.toNat) (by omega) hQ₀
    (by rw [hmN]; exact hV) hδ hder hvars r hval1 hval2

open Classical in
/-- **`thm:cell-cut`** (Full-unit integral cut theorem) for a connected profile, with the
paper's `m ∈ ℤ ∖ {0}`. -/
theorem thm_cell_cut_full_int {n : ℕ} (P : Profile n) (c : ℕ)
    (hκ : betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lam) ^ c)
    (hint : ∀ (a b : Fin n) (_ : (b : ℕ) = a + 1), P.g a + P.g b < P.r b.castSucc)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) (hspan : P.xi 0 = L + d + 1)
    {m : ℤ} (hm : m ≠ 0) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ P.xi P.zeta) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ P.xi P.zeta) = (α : ℚ) • Q₀)
    (hder : pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ = (X 1 : CompleteRing) ^ c)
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
  have := thm_cell_cut_board_int hXa hYa hr (profile_hessenberg P hint) hgap hL hd hY0 hspan'
    hlast hm hQ₀ hV hδ (by rw [hcc]; exact hder) hvars r hval1 hval2
  rw [hcc] at this
  exact this

end SkewRibbonPeriod
