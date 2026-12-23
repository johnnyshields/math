-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/CapSigns.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/CapSigns.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/CapSigns.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.IndicatorCapSigns
import SkewRibbonPeriod.WholeSign.ShiftHeights
import SkewRibbonPeriod.Empty.ZeroRemainderWindows

/-!
# The cap ledger as a height profile and a filter

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `tab:cap-signs`, the active ledger after it, and the sign argument of
`thm:scalar-synchronization`), with the cap heights of `eq:cap-height-pole`.

With `H(u) = #{X > u} - #{Y > u}`, a surviving row replacement `x ↦ x - q` has relative-sign
exponent `H(x - q - 1) - H(x - 1)` modulo two, and a surviving column replacement `y ↦ y + q` has
`H(y) - H(y + q)` (`row_parity`, `col_parity`; the second equalities of `eq:shift-sign`).  Every
shift touching a cap therefore reads its sign off the two cap profiles
`H(M + u) - H(M - q + u) = -1_{σ ≤ u}` and `H(u) - H(q + u) = -1_{u < τ}`, `-1 ≤ u ≤ c`
(`CapProfile`, which is `eq:cap-height-pole` against the returned heights `1 + h_D`).  A row
leaving the upper cap at `M + v` has sign `(-1)^{1_{v > σ}}`, a column entering it at `M + v` has
`(-1)^{1_{v ≥ σ}}`, a row entering the lower cap at `v` has `(-1)^{1_{v ≤ τ}}`, and a column
leaving it at `v` has `(-1)^{1_{v < τ}}`: the four rows of `tab:cap-signs`, with the active anchors
`σ`, `τ` included.

The filter removes exactly the wrong-sign records: no surviving row lands at or below `τ`
(`LowRowsAbove`), none leaves the upper cap above `σ` (`UpRowsBelow`), no surviving column leaves
the lower cap below `τ` (`LowColsAbove`), and none enters the upper cap at or above `σ`
(`UpColsBelow`).
The mixed state `10` uses the row pair, `01` the column pair, and the ordinary state `00` the lower
rows and upper columns with the clock `λ = (M - q + σ) - τ = a + σ - τ` of `eq:complementary`.  On
a profile, these give `RowsEvenCap`, `ColsEvenCap` and `ShiftsWeightedCap`
(`rowsEvenCap_of_filter`, `colsEvenCap_of_filter`, `shiftsWeightedCap_of_filter`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

section Parity

variable {k : ℕ} (X Y : Fin k → ℤ)

theorem srcHeight_pred (u : ℤ) :
    srcHeight X Y (u - 1) = srcHeight X Y u + (Finset.univ.filter fun i => X i = u).card
      - (Finset.univ.filter fun j => Y j = u).card := by
  unfold srcHeight
  have h1 := card_gt_pred X u
  have h2 := card_gt_pred Y u
  have h3 := card_ge_eq X u
  have h4 := card_ge_eq Y u
  omega

/-- **Row parity.**  A replacement `x ↦ w` onto a label absent from `X` has exponent
`H(w - 1) - H(x - 1)` modulo two. -/
theorem row_parity {w x : ℤ} (hwx : w < x) (hw : ∀ i, X i ≠ w) :
    ∃ m : ℤ, (((Finset.univ.filter fun i => w < X i ∧ X i < x).card +
        (Finset.univ.filter fun j => w ≤ Y j ∧ Y j < x).card : ℕ) : ℤ) =
      srcHeight X Y (w - 1) - srcHeight X Y (x - 1) + 2 * m := by
  have h := row_height_form X Y hwx
  have hp := srcHeight_pred X Y w
  have h0 : (Finset.univ.filter fun i => X i = w).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun i _ => hw i
  refine ⟨(Finset.univ.filter fun j => w ≤ Y j ∧ Y j < x).card, ?_⟩
  rw [h0] at hp
  push_cast at hp ⊢
  linarith

/-- **Column parity.**  A replacement `y ↦ v` onto a label absent from `Y` has exponent
`H(y) - H(v)` modulo two. -/
theorem col_parity {y v : ℤ} (hyv : y < v) (hv : ∀ j, Y j ≠ v) :
    ∃ m : ℤ, (((Finset.univ.filter fun j => y < Y j ∧ Y j < v).card +
        (Finset.univ.filter fun i => y < X i ∧ X i ≤ v).card : ℕ) : ℤ) =
      srcHeight X Y y - srcHeight X Y v + 2 * m := by
  have h := col_height_form X Y hyv
  have hp := srcHeight_pred X Y v
  have h0 : (Finset.univ.filter fun j => Y j = v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hv j
  refine ⟨(Finset.univ.filter fun j => y < Y j ∧ Y j < v).card, ?_⟩
  rw [h0] at hp
  push_cast at h hp ⊢
  linarith

theorem even_of_cast {e : ℕ} {m : ℤ} (h : (e : ℤ) = 2 * m) : Even e :=
  (Int.even_coe_nat e).mp ⟨m, by omega⟩

theorem odd_of_cast {e : ℕ} {m : ℤ} (h : (e : ℤ) = 1 + 2 * m) : Odd e :=
  (Int.odd_coe_nat e).mp ⟨m, by omega⟩

end Parity

section Ledger

variable {n : ℕ} (P : Profile n) (q : ℕ)

/-- **The cap profiles** (`eq:cap-height-pole` against the returned heights): the upper cap height
drops by one from the active index `σ` on, and the lower cap height below `τ`. -/
def CapProfile (c M σ τ : ℤ) : Prop :=
  (∀ u, -1 ≤ u → u ≤ c →
    srcHeight P.xi P.zeta (M + u) - srcHeight P.xi P.zeta (M - q + u) =
      -(if σ ≤ u then 1 else 0)) ∧
  ∀ u, -1 ≤ u → u ≤ c →
    srcHeight P.xi P.zeta u - srcHeight P.xi P.zeta (q + u) = -(if u < τ then 1 else 0)

/-- No surviving row replacement lands in the lower cap at or below `τ`. -/
def LowRowsAbove (c τ : ℤ) : Prop :=
  ∀ r : Fin (n + 1), 0 ≤ P.xi r - q → (∀ i, P.xi i ≠ P.xi r - q) → P.xi r - q ≤ c →
    τ < P.xi r - q

/-- No surviving row replacement leaves the upper cap above `σ`. -/
def UpRowsBelow (M σ : ℤ) : Prop :=
  ∀ r : Fin (n + 1), 0 ≤ P.xi r - q → (∀ i, P.xi i ≠ P.xi r - q) → M ≤ P.xi r →
    P.xi r - M ≤ σ

/-- No surviving column replacement leaves the lower cap below `τ`. -/
def LowColsAbove (c τ : ℤ) : Prop :=
  ∀ c' : Fin (n + 1), (∃ i, P.zeta c' + q ≤ P.xi i) → (∀ j, P.zeta j ≠ P.zeta c' + q) →
    P.zeta c' ≤ c → τ ≤ P.zeta c'

/-- No surviving column replacement enters the upper cap at or above `σ`. -/
def UpColsBelow (M σ : ℤ) : Prop :=
  ∀ c' : Fin (n + 1), (∃ i, P.zeta c' + q ≤ P.xi i) → (∀ j, P.zeta j ≠ P.zeta c' + q) →
    M ≤ P.zeta c' + q → P.zeta c' + q - M < σ

variable {P q} {c M σ τ : ℤ}

/-- **Mixed state `10`.** -/
theorem rowsEvenCap_of_filter (hq : 0 < q) (hpr : CapProfile P q c M σ τ)
    (htop : ∀ i, P.xi i ≤ M + c) (hlo : LowRowsAbove P q c τ) (hup : UpRowsBelow P q M σ) :
    RowsEvenCap P q c M := by
  intro r h0 hf hcap
  obtain ⟨m, hm⟩ := row_parity P.xi P.zeta (w := P.xi r - q) (x := P.xi r) (by omega) hf
  apply even_of_cast (m := m)
  rcases hcap with hw | hx
  · have hτ := hlo r h0 hf hw
    have h := hpr.2 (P.xi r - q - 1) (by omega) (by omega)
    rw [show (q : ℤ) + (P.xi r - q - 1) = P.xi r - 1 by ring, ite_eq_right (by omega)] at h
    push_cast at hm ⊢
    linarith
  · have hσ := hup r h0 hf hx
    have h := hpr.1 (P.xi r - M - 1) (by omega) (by have := htop r; omega)
    rw [show M + (P.xi r - M - 1) = P.xi r - 1 by ring,
      show M - q + (P.xi r - M - 1) = P.xi r - q - 1 by ring, ite_eq_right (by omega)] at h
    push_cast at hm ⊢
    linarith

/-- **Mixed state `01`.** -/
theorem colsEvenCap_of_filter (hq : 0 < q) (hpr : CapProfile P q c M σ τ)
    (htop : ∀ i, P.xi i ≤ M + c) (hζ : ∀ j, 0 ≤ P.zeta j)
    (hlo : LowColsAbove P q c τ) (hup : UpColsBelow P q M σ) :
    ColsEvenCap P q c M := by
  intro c' h0 hf hcap
  obtain ⟨m, hm⟩ := col_parity P.xi P.zeta (y := P.zeta c') (v := P.zeta c' + q) (by omega) hf
  apply even_of_cast (m := m)
  rcases hcap with hy | hy
  · have hτ := hlo c' h0 hf hy
    have h := hpr.2 (P.zeta c') (by have := hζ c'; omega) hy
    rw [ite_eq_right (by omega), add_comm (q : ℤ)] at h
    push_cast at hm ⊢
    linarith
  · have hσ := hup c' h0 hf hy
    obtain ⟨i, hi⟩ := h0
    have h := hpr.1 (P.zeta c' + q - M) (by omega) (by have := htop i; omega)
    rw [show M + (P.zeta c' + q - M) = P.zeta c' + q by ring,
      show M - q + (P.zeta c' + q - M) = P.zeta c' by ring, ite_eq_right (by omega)] at h
    push_cast at hm ⊢
    linarith

/-- **Ordinary state `00`**, at `r_* = M - q + σ`. -/
theorem shiftsWeightedCap_of_filter (hq : 0 < q) (hpr : CapProfile P q c M σ τ)
    (htop : ∀ i, P.xi i ≤ M + c) (hζ : ∀ j, 0 ≤ P.zeta j) (hσ0 : 0 ≤ σ) (hτc : τ ≤ c)
    (hcM : c + q ≤ M) (hlo : LowRowsAbove P q c τ) (hup : UpColsBelow P q M σ) :
    ShiftsWeightedCap P q (M - q + σ) τ c M := by
  refine ⟨fun r h0 hf hcap => ?_, fun c' h0 hf hcap => ?_⟩
  · obtain ⟨m, hm⟩ := row_parity P.xi P.zeta (w := P.xi r - q) (x := P.xi r) (by omega) hf
    rcases hcap with hw | hx
    · have hτ := hlo r h0 hf hw
      have h := hpr.2 (P.xi r - q - 1) (by omega) (by omega)
      rw [show (q : ℤ) + (P.xi r - q - 1) = P.xi r - 1 by ring, ite_eq_right (by omega)] at h
      rw [(even_of_cast (m := m) (by push_cast at hm ⊢; linarith)).neg_one_pow, one_mul]
      omega
    · have h := hpr.1 (P.xi r - M - 1) (by omega) (by have := htop r; omega)
      rw [show M + (P.xi r - M - 1) = P.xi r - 1 by ring,
        show M - q + (P.xi r - M - 1) = P.xi r - q - 1 by ring] at h
      split_ifs at h with hs
      · rw [(odd_of_cast (m := m) (by push_cast at hm ⊢; linarith)).neg_one_pow]
        omega
      · rw [(even_of_cast (m := m) (by push_cast at hm ⊢; linarith)).neg_one_pow, one_mul]
        omega
  · obtain ⟨m, hm⟩ := col_parity P.xi P.zeta (y := P.zeta c') (v := P.zeta c' + q) (by omega) hf
    rcases hcap with hy | hy
    · have h := hpr.2 (P.zeta c') (by have := hζ c'; omega) hy
      rw [add_comm (q : ℤ)] at h
      split_ifs at h with hs
      · rw [(odd_of_cast (m := m - 1) (by push_cast at hm ⊢; linarith)).neg_one_pow]
        omega
      · rw [(even_of_cast (m := m) (by push_cast at hm ⊢; linarith)).neg_one_pow, one_mul]
        omega
    · have hσ := hup c' h0 hf hy
      obtain ⟨i, hi⟩ := h0
      have h := hpr.1 (P.zeta c' + q - M) (by omega) (by have := htop i; omega)
      rw [show M + (P.zeta c' + q - M) = P.zeta c' + q by ring,
        show M - q + (P.zeta c' + q - M) = P.zeta c' by ring, ite_eq_right (by omega)] at h
      rw [(even_of_cast (m := m) (by push_cast at hm ⊢; linarith)).neg_one_pow, one_mul]
      omega

end Ledger

theorem xi_le_span {S : Diagram} (hS : IsConnectedSkew S) (i) :
    (cellProfile S).2.xi i ≤ (span S : ℤ) := by
  rw [span_eq_xi_zero hS]
  exact (cellProfile S).2.xi_strictAnti.antitone (Fin.zero_le i)

theorem zeta_nonneg (S : Diagram) (j) : 0 ≤ (cellProfile S).2.zeta j := by
  rw [← (cellProfile S).2.zeta_last]
  exact (cellProfile S).2.zeta_strictAnti.antitone (Fin.le_last j)

end SkewRibbonPeriod
