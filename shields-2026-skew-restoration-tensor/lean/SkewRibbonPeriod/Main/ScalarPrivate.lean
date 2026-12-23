-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/ScalarPrivate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/ScalarPrivate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/ScalarPrivate.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.ScalarProfile
import SkewRibbonPeriod.Main.WholeLowCorner
import SkewRibbonPeriod.Reduction.HeightChain
import SkewRibbonPeriod.Reduction.RowAxis
import SkewMarkedFactor.MixedVanishing
import SkewRibbonPeriod.Reduction.CoincidentClock
import SkewRibbonPeriod.Empty.SeamExit

/-!
# The private terms and the Hall zero

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, the private terms after `lem:shift-sign` and `eq:private-weights`) and section
"The complete scalar and its second channel" (`sec:response`, `eq:whole-observers`: "The original
mixed chart supplies `O_H = 0`").

The count of column labels minus row labels in a window of positions telescopes to a height
difference (`count_diff_height`).  Under `𝒫(g, c)` the height is `q`-periodic from `c` on
(`heights_shift`), so a surviving private row shift `k + q → k` or column shift `k → k + q`,
`c < k`, `k + q < L g`, has even relative sign exponent (`private_rows_even`,
`private_cols_even`): "Both have relative sign `+1`."  A mixed chart of the competing parent at
period `q` gives the Hall zero `δ_q s_F = 0` (`hall_zero_of_mixed`).

`CapShiftSigns` is `ShiftSumSigns` with both of these discharged: the signs it asks for are those
of the shifts touching the caps (`tab:cap-signs`, the active ledger, and the filter of
`thm:end-filter`), and the mixed alternatives ask for a mixed competing chart instead of the Hall
zero.  `shiftSumSigns_of_cap` derives `ShiftSumSigns` from it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

section Count

variable {m : ℕ} (f : Fin m → ℤ)

/-- The labels of an injective list in `[lo, hi)`. -/
noncomputable def cnt (lo hi : ℤ) : ℕ := (Finset.univ.filter fun i => lo ≤ f i ∧ f i < hi).card

theorem cnt_succ (hf : Function.Injective f) {lo hi : ℤ} (h : lo ≤ hi) :
    cnt f lo (hi + 1) = cnt f lo hi + if ∃ i, f i = hi then 1 else 0 := by
  classical
  unfold cnt
  have e : (Finset.univ.filter fun i => lo ≤ f i ∧ f i < hi + 1) =
      (Finset.univ.filter fun i => lo ≤ f i ∧ f i < hi) ∪ Finset.univ.filter fun i => f i = hi := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  rw [e, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hex
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.card_eq_one]
      refine ⟨i, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj => hf (hj.trans hi.symm), fun hj => hj ▸ hi⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ hi => hex ⟨i, hi⟩
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

end Count

variable {S : Diagram}

/-- **The window count is a height difference.** -/
theorem count_diff_height (hS : IsConnectedSkew S) (a : ℕ) :
    ∀ m : ℕ, a + m < span S →
      (cnt (cellProfile S).2.zeta (a + 1) (a + 1 + m) : ℤ) -
          cnt (cellProfile S).2.xi (a + 1) (a + 1 + m) =
        SkewGluing.height S (minContent S + ((a + m : ℕ) : ℤ)) -
          SkewGluing.height S (minContent S + (a : ℤ)) := by
  set P := (cellProfile S).2
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : ∀ {k : ℕ} (f : Fin k → ℤ), cnt f ((a : ℤ) + 1) ((a : ℤ) + 1 + ((0 : ℕ) : ℤ)) = 0 := by
      intro k f
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      push_cast at hi
      omega
    rw [h0, h0, Nat.add_zero]
    simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have e : (a : ℤ) + 1 + ((m + 1 : ℕ) : ℤ) = ((a : ℤ) + 1 + m) + 1 := by push_cast; ring
    rw [e, cnt_succ _ P.zeta_strictAnti.injective (by omega),
      cnt_succ _ P.xi_strictAnti.injective (by omega)]
    have hk1 : (1 : ℤ) ≤ (a : ℤ) + 1 + m := by omega
    have hk2 : (a : ℤ) + 1 + m < span S := by omega
    have hA := wordA_eq_ind hS hk1 hk2
    have hB := wordB_eq_ind hS hk1 hk2
    have hs := height_succ_words S (a + m)
    have e2 : (((a + m + 1 : ℕ)) : ℤ) = (a : ℤ) + 1 + m := by push_cast; ring
    rw [e2] at hs
    rw [show a + (m + 1) = a + m + 1 by ring, e2, hs]
    have h1' : (cnt P.zeta ((a : ℤ) + 1) ((a : ℤ) + 1 + m) : ℤ) -
        cnt P.xi ((a : ℤ) + 1) ((a : ℤ) + 1 + m) =
        SkewGluing.height S (minContent S + ((a + m : ℕ) : ℤ)) -
          SkewGluing.height S (minContent S + (a : ℤ)) := h1
    clear h1 ih
    have cA : ((if ∃ i, P.zeta i = (a : ℤ) + 1 + m then 1 else 0 : ℕ) : ℤ) =
        wordA S ((a : ℤ) + 1 + m) := by rw [hA]; split_ifs <;> rfl
    have cB : ((if ∃ i, P.xi i = (a : ℤ) + 1 + m then 1 else 0 : ℕ) : ℤ) =
        wordB S ((a : ℤ) + 1 + m) := by rw [hB]; split_ifs <;> rfl
    push_cast [cA, cB] at h1' ⊢
    linarith

/-- Under `𝒫(g, v)` the height repeats under shifts by multiples of `g` from `v` on. -/
theorem heights_shift {g v : ℕ} (h : HasPHeights S g v) (m : ℕ) :
    ∀ j : ℕ, v ≤ j → j + m * g < (span S / g) * g →
      SkewGluing.height S (minContent S + ((j + m * g : ℕ) : ℤ)) =
        SkewGluing.height S (minContent S + (j : ℤ)) := by
  induction m with
  | zero => intro j _ _; simp
  | succ m ih =>
    intro j hj hjm
    have h1 := ih j hj (by nlinarith)
    have h2 := h.period_from (j := j + m * g) (by omega) (by nlinarith)
    rw [show j + (m + 1) * g = j + m * g + g by ring, h2, h1]

/-- **Private rows.**  A surviving row shift `x → w = x - q` with `c < w` and `x < L g` has even
relative sign exponent. -/
theorem private_rows_even (hS : IsConnectedSkew S) {g v L B : ℕ} (h : HasPHeights S g v)
    (hspan : span S = L * g + v) (hvg : v < g) (r : Fin ((cellProfile S).1 + 1))
    (hw : (v : ℤ) < (cellProfile S).2.xi r - (B * g : ℕ))
    (hx : (cellProfile S).2.xi r < ((L * g : ℕ) : ℤ))
    (hfresh : ∀ i, (cellProfile S).2.xi i ≠ (cellProfile S).2.xi r - (B * g : ℕ)) :
    Even ((Finset.univ.filter fun i =>
        (cellProfile S).2.xi r - (B * g : ℕ) < (cellProfile S).2.xi i ∧
        (cellProfile S).2.xi i < (cellProfile S).2.xi r).card +
      (Finset.univ.filter fun j => (cellProfile S).2.xi r - (B * g : ℕ) ≤ (cellProfile S).2.zeta j ∧
        (cellProfile S).2.zeta j < (cellProfile S).2.xi r).card) := by
  set P := (cellProfile S).2
  have hg : 0 < g := by omega
  have hdiv : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hvg, zero_add]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) + 1 = P.xi r - (B * g : ℕ) := ⟨(P.xi r - (B * g : ℕ) - 1).toNat,
    by omega⟩
  have hx' : P.xi r = (a : ℤ) + 1 + ((B * g : ℕ) : ℤ) := by omega
  have hc := count_diff_height hS a (B * g)
    (by push_cast at hx hx' ⊢; rw [hspan]; nlinarith)
  have hper := heights_shift h B a (by omega)
    (by rw [hdiv]; push_cast at hx hx' ⊢; omega)
  rw [hper, sub_self] at hc
  have eX : (Finset.univ.filter fun i => P.xi r - (B * g : ℕ) < P.xi i ∧ P.xi i < P.xi r).card =
      cnt P.xi (a + 1) (a + 1 + (B * g : ℕ)) := by
    unfold cnt; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hfresh i
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  have eY : (Finset.univ.filter fun j => P.xi r - (B * g : ℕ) ≤ P.zeta j ∧ P.zeta j < P.xi r).card =
      cnt P.zeta (a + 1) (a + 1 + (B * g : ℕ)) := by
    unfold cnt; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  rw [eX, eY]
  have : cnt P.zeta (a + 1) (a + 1 + (B * g : ℕ)) = cnt P.xi (a + 1) (a + 1 + (B * g : ℕ)) := by
    exact_mod_cast sub_eq_zero.mp hc
  rw [this]
  exact ⟨_, rfl⟩

/-- **Private columns.**  A surviving column shift `y → v = y + q` with `c < y` and `y + q < L g`
has even relative sign exponent. -/
theorem private_cols_even (hS : IsConnectedSkew S) {g v L B : ℕ} (h : HasPHeights S g v)
    (hspan : span S = L * g + v) (hvg : v < g) (c : Fin ((cellProfile S).1 + 1))
    (hy : (v : ℤ) < (cellProfile S).2.zeta c)
    (hyq : (cellProfile S).2.zeta c + (B * g : ℕ) < ((L * g : ℕ) : ℤ))
    (hfresh : ∀ j, (cellProfile S).2.zeta j ≠ (cellProfile S).2.zeta c + (B * g : ℕ)) :
    Even ((Finset.univ.filter fun j => (cellProfile S).2.zeta c < (cellProfile S).2.zeta j ∧
        (cellProfile S).2.zeta j < (cellProfile S).2.zeta c + (B * g : ℕ)).card +
      (Finset.univ.filter fun i => (cellProfile S).2.zeta c < (cellProfile S).2.xi i ∧
        (cellProfile S).2.xi i ≤ (cellProfile S).2.zeta c + (B * g : ℕ)).card) := by
  set P := (cellProfile S).2
  have hg : 0 < g := by omega
  have hdiv : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hvg, zero_add]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = P.zeta c := ⟨(P.zeta c).toNat, by omega⟩
  have hc := count_diff_height hS a (B * g)
    (by push_cast at hyq ⊢; rw [hspan]; nlinarith)
  have hper := heights_shift h B a (by omega) (by rw [hdiv]; push_cast at hyq ⊢; omega)
  rw [hper, sub_self] at hc
  have eY : (Finset.univ.filter fun j =>
      P.zeta c < P.zeta j ∧ P.zeta j < P.zeta c + (B * g : ℕ)).card =
      cnt P.zeta (a + 1) (a + 1 + (B * g : ℕ)) := by
    unfold cnt; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hfresh j
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  have eX : (Finset.univ.filter fun i => P.zeta c < P.xi i ∧ P.xi i ≤ P.zeta c + (B * g : ℕ)).card =
      cnt P.xi (a + 1) (a + 1 + (B * g : ℕ)) := by
    unfold cnt; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  rw [eY, eX]
  have : cnt P.zeta (a + 1) (a + 1 + (B * g : ℕ)) = cnt P.xi (a + 1) (a + 1 + (B * g : ℕ)) := by
    exact_mod_cast sub_eq_zero.mp hc
  rw [this]
  exact ⟨_, rfl⟩

/-- **The original mixed chart supplies the Hall zero** (`eq:whole-observers`): a mixed competing
chart of period `q` gives `δ_q s_F = 0` on the source's own Jacobi--Trudi determinant. -/
theorem hall_zero_of_mixed {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    (hm : χ'.ω.case.IsMixed) :
    Response.hallDer c.q (cellProfile F).2.schur = 0 := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hq : ((χ'.ω.period.toNat : ℕ)) = c.q := rfl
  have h := SkewMarkedFactor.mixed_period_derivative_zero c.minH.1.2.2.2.readoutLegal hm
    c.minH.1.1 (k := 1) one_pos
  rw [one_mul, hq] at h
  rw [← cellSchur_of_isConnectedSkew hFc, c.schur, chart_schur_of_isChartOf c.minH.2.1]
  exact h

section Cap

variable {n : ℕ}

/-- Row parity of every surviving row replacement touching a cap: `w ≤ c` or `x ≥ L g`. -/
def RowsEvenCap (P : Profile n) (q : ℕ) (v M : ℤ) : Prop :=
  ∀ r : Fin (n + 1), 0 ≤ P.xi r - q → (∀ i, P.xi i ≠ P.xi r - q) →
    (P.xi r - q ≤ v ∨ M ≤ P.xi r) →
    Even ((Finset.univ.filter fun i => P.xi r - q < P.xi i ∧ P.xi i < P.xi r).card +
      (Finset.univ.filter fun j => P.xi r - q ≤ P.zeta j ∧ P.zeta j < P.xi r).card)

/-- Column parity of every surviving column replacement touching a cap: `y ≤ c` or
`y + q ≥ L g`. -/
def ColsEvenCap (P : Profile n) (q : ℕ) (v M : ℤ) : Prop :=
  ∀ c : Fin (n + 1), (∃ i, P.zeta c + q ≤ P.xi i) → (∀ j, P.zeta j ≠ P.zeta c + q) →
    (P.zeta c ≤ v ∨ M ≤ P.zeta c + q) →
    Even ((Finset.univ.filter fun j => P.zeta c < P.zeta j ∧ P.zeta j < P.zeta c + q).card +
      (Finset.univ.filter fun i => P.zeta c < P.xi i ∧ P.xi i ≤ P.zeta c + q).card)

/-- Relative sign times weight of every surviving replacement touching a cap is nonpositive. -/
def ShiftsWeightedCap (P : Profile n) (q : ℕ) (rStar τ v M : ℤ) : Prop :=
  (∀ r : Fin (n + 1), 0 ≤ P.xi r - q → (∀ i, P.xi i ≠ P.xi r - q) →
    (P.xi r - q ≤ v ∨ M ≤ P.xi r) →
    (-1 : ℤ) ^ ((Finset.univ.filter fun i => P.xi r - q < P.xi i ∧ P.xi i < P.xi r).card +
      (Finset.univ.filter fun j => P.xi r - q ≤ P.zeta j ∧ P.zeta j < P.xi r).card) *
        (P.xi r - q - rStar) ≤ 0) ∧
  ∀ c : Fin (n + 1), (∃ i, P.zeta c + q ≤ P.xi i) → (∀ j, P.zeta j ≠ P.zeta c + q) →
    (P.zeta c ≤ v ∨ M ≤ P.zeta c + q) →
    (-1 : ℤ) ^ ((Finset.univ.filter fun j => P.zeta c < P.zeta j ∧ P.zeta j < P.zeta c + q).card +
      (Finset.univ.filter fun i => P.zeta c < P.xi i ∧ P.xi i ≤ P.zeta c + q).card) *
        (τ - P.zeta c) ≤ 0

end Cap

section Lift

variable {S : Diagram} (hS : IsConnectedSkew S) {g v L B : ℕ} (h : HasPHeights S g v)
  (hspan : span S = L * g + v) (hvg : v < g)

include hS h hspan hvg

theorem rowsEven_of_cap (hc : RowsEvenCap (cellProfile S).2 (B * g) v ((L * g : ℕ) : ℤ)) :
    RowsEven (cellProfile S).2 (B * g) := by
  intro r h0 hf
  by_cases hcap : (cellProfile S).2.xi r - (B * g : ℕ) ≤ v ∨
      ((L * g : ℕ) : ℤ) ≤ (cellProfile S).2.xi r
  · exact hc r h0 hf hcap
  · push Not at hcap
    exact private_rows_even hS h hspan hvg r hcap.1 hcap.2 hf

theorem colsEven_of_cap (hc : ColsEvenCap (cellProfile S).2 (B * g) v ((L * g : ℕ) : ℤ)) :
    ColsEven (cellProfile S).2 (B * g) := by
  intro c h0 hf
  by_cases hcap : (cellProfile S).2.zeta c ≤ v ∨
      ((L * g : ℕ) : ℤ) ≤ (cellProfile S).2.zeta c + (B * g : ℕ)
  · exact hc c h0 hf hcap
  · push Not at hcap
    exact private_cols_even hS h hspan hvg c hcap.1 hcap.2 hf

theorem shiftsWeighted_of_cap {rStar τ : ℤ} (hrs : ((L * g : ℕ) : ℤ) ≤ rStar + (B * g : ℕ))
    (hτ : τ ≤ v)
    (hc : ShiftsWeightedCap (cellProfile S).2 (B * g) rStar τ v ((L * g : ℕ) : ℤ)) :
    ShiftsWeighted (cellProfile S).2 (B * g) rStar τ := by
  refine ⟨fun r h0 hf => ?_, fun c h0 hf => ?_⟩
  · by_cases hcap : (cellProfile S).2.xi r - (B * g : ℕ) ≤ v ∨
        ((L * g : ℕ) : ℤ) ≤ (cellProfile S).2.xi r
    · exact hc.1 r h0 hf hcap
    · push Not at hcap
      obtain ⟨e, he⟩ := private_rows_even hS h hspan hvg r hcap.1 hcap.2 hf
      rw [he, ← two_mul, pow_mul]
      norm_num
      omega
  · by_cases hcap : (cellProfile S).2.zeta c ≤ v ∨
        ((L * g : ℕ) : ℤ) ≤ (cellProfile S).2.zeta c + (B * g : ℕ)
    · exact hc.2 c h0 hf hcap
    · push Not at hcap
      obtain ⟨e, he⟩ := private_cols_even hS h hspan hvg c hcap.1 hcap.2 hf
      rw [he, ← two_mul, pow_mul]
      norm_num
      omega

end Lift

/-- `ShiftSumSigns` with the private terms and the Hall zero discharged: the signs it asks for are
those of the surviving shifts touching a cap (`tab:cap-signs`, the active ledger, and the filter of
`thm:end-filter`), with `c` and `L g` the cap boundaries; a mixed alternative asks for a mixed
competing chart, which supplies the Hall zero. -/
def CapShiftSigns : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    (χ'.ω.case.IsMixed ∧ RowsEvenCap (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ)) ∨
    (χ'.ω.case.IsMixed ∧ ColsEvenCap (cellProfile F).2 (B * g) r ((L * g : ℕ) : ℤ)) ∨
    (∃ rStar τ : ℤ, ((L * g : ℕ) : ℤ) ≤ rStar + (B * g : ℕ) ∧ τ ≤ r ∧
      clockDer (B * g) ((rStar - τ : ℤ) : ℚ) (cellProfile F).2.schur = 0 ∧
      ShiftsWeightedCap (cellProfile F).2 (B * g) rStar τ r ((L * g : ℕ) : ℤ)) ∨
    ∃ rStar τ : ℤ, ((L * g : ℕ) : ℤ) ≤ rStar + (B * g : ℕ) ∧ τ ≤ r ∧
      clockDer (B * g) ((rStar - τ : ℤ) : ℚ) (cellProfile (antitranspose F)).2.schur = 0 ∧
      ShiftsWeightedCap (cellProfile (antitranspose F)).2 (B * g) rStar τ r ((L * g : ℕ) : ℤ)

/-- **The private terms and the Hall zero.** -/
theorem shiftSumSigns_of_cap (h : CapShiftSigns) : ShiftSumSigns := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hP := (wholeParentP_both c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg).1
  obtain ⟨t, hFt⟩ := c.minF.2.1
  have hPF : HasPHeights F g r := by rw [hFt]; exact hP.hasPHeights.translate_of t
  have hPA : HasPHeights (antitranspose F) g r := hPF.antitranspose_of
  have hAc := isConnectedSkew_antitranspose hFc
  have hspA : span (antitranspose F) = L * g + r := by rw [span_antitranspose]; exact hspan
  have hq : c.q = B * g := hqB
  rcases h c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg with ⟨hm, hs⟩ | ⟨hm, hs⟩ |
    ⟨rStar, τ, hrs, hτ, h0, hs⟩ | ⟨rStar, τ, hrs, hτ, h0, hs⟩
  · exact Or.inl ⟨hq ▸ hall_zero_of_mixed c hm, rowsEven_of_cap hFc hPF hspan hrg hs⟩
  · exact Or.inr (Or.inl ⟨hq ▸ hall_zero_of_mixed c hm, colsEven_of_cap hFc hPF hspan hrg hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rStar, τ, hrs, hτ, h0,
      shiftsWeighted_of_cap hFc hPF hspan hrg hrs hτ hs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rStar, τ, hrs, hτ, h0,
      shiftsWeighted_of_cap hAc hPA hspA hrg hrs hτ hs⟩))

/-- **`thm:main`**, with the scalar synchronization reduced to the cap signs. -/
theorem period_rigidity_capSigns (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hCS : CapShiftSigns)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_shiftSigns hRC hNL hEmp hZ1 hZ2 hTwo hOne hSync (shiftSumSigns_of_cap hCS)
    hJ hline hs hn hF hH hpq hD

/-- **`thm:main`**, with the empty exit discharged (`emptyExit`) and the scalar synchronization
reduced to the cap signs. -/
theorem period_rigidity_capSigns_empty (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hCS : CapShiftSigns)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_capSigns hRC hNL (emptyExit hRC) hZ1 hZ2 hTwo hOne hSync hCS
    hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
