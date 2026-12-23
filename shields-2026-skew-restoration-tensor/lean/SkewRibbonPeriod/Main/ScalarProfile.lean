-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/ScalarProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/ScalarProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/ScalarProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.HallNoncancel
import SkewRibbonPeriod.Main.ScalarWords
import SkewRibbonPeriod.Empty.SeamWords

/-!
# The shift sums on the original source

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `thm:scalar-synchronization`): the three closing arguments of the proof, read on
the full beta lists `X = ξ`, `Y = ζ` of the original source `F`.

A connected profile has positive height on `[0, ξ₀)` in both readings (`profile_row_height`,
`profile_col_height`), so every surviving replacement is a feasible weak shift.  Hence:

* mixed state `10`: a row Hall zero with every surviving row replacement of positive relative
  sign leaves no surviving row shift, which is `1_{k+q ∈ X} ≤ 1_{k ∈ X}` (`rows_inclusion`);
* mixed state `01`: dually `1_{k ∈ Y} ≤ 1_{k+q ∈ Y}` (`cols_inclusion`);
* ordinary: the whole shift `eq:whole-shift` with relative sign times weight of one sign leaves
  surviving rows only at `x - q = r_*` and surviving columns only at `y = τ`.  With
  `r_* + q ≥ L g` and `τ ≤ c`, no private comparison `c < k`, `k + q < L g` is affected, and the
  the row inclusion holds on the open middle (`ordinary_rows_inclusion`); read on the whole
  antitransposition (a negative original clock), it is the column inclusion of `F`.

`ShiftSumSigns` names what the cap ledger (`tab:cap-signs`), the private weights
(`eq:private-weights`), the end-pole filter (`thm:end-filter`) and the type and clock
compatibility (`prop:clocks`) supply to these arguments: in the hard domain one of the three
alternatives, with its original Hall or clock zero and the sign of every surviving summand.
`oneWordSynchronization_of_signs` derives `OneWordSynchronization` from it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix MvPolynomial Response

variable {n : ℕ}

/-- The row height of a profile is positive on `[0, ξ₀)`. -/
theorem profile_row_height (P : Profile n) (u : ℤ) (hu : 0 ≤ u) (i : Fin (n + 1))
    (hi : u < P.xi i) :
    (Finset.univ.filter fun j => u < P.zeta j).card + 1 ≤
      (Finset.univ.filter fun i => u < P.xi i).card := by
  classical
  have h0 : u < P.xi 0 := lt_of_lt_of_le hi (P.xi_strictAnti.antitone (Fin.zero_le i))
  -- `j ↦ j + 1` maps `{ζ > u}` into `{ξ > u} \ {0}`
  have hlast : ∀ j : Fin (n + 1), u < P.zeta j → (j : ℕ) < n := by
    intro j hj
    by_contra h
    have : j = Fin.last n := Fin.ext (by have := j.2; simp; omega)
    rw [this, P.zeta_last] at hj
    omega
  let f : Fin (n + 1) → Fin (n + 1) := fun j => if h : (j : ℕ) < n then (⟨j, h⟩ : Fin n).succ
    else 0
  have hmap : ∀ j ∈ Finset.univ.filter (fun j => u < P.zeta j),
      f j ∈ (Finset.univ.filter fun i => u < P.xi i).erase 0 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjn := hlast j hj
    simp only [f, dite_eq_left hjn, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Fin.succ_ne_zero _, ?_⟩
    have hg := P.xi_succ_sub_zeta_castSucc ⟨j, hjn⟩
    have e : (⟨j, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
    rw [e] at hg
    omega
  have hinj : Set.InjOn f (Finset.univ.filter (fun j => u < P.zeta j) : Set (Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have ha' := hlast a ha
    have hb' := hlast b hb
    simp only [f, dite_eq_left ha', dite_eq_left hb'] at hab
    exact Fin.ext (by have := congrArg Fin.val hab; simpa using this)
  have h1 := Finset.card_le_card_of_injOn f hmap hinj
  have h2 := Finset.card_erase_of_mem (show (0 : Fin (n + 1)) ∈
    Finset.univ.filter (fun i => u < P.xi i) by simp [h0])
  have h3 : 0 < (Finset.univ.filter fun i => u < P.xi i).card :=
    Finset.card_pos.mpr ⟨0, by simp [h0]⟩
  omega

/-- The column height of a profile is positive on `(ζ_last, ξ₀]`. -/
theorem profile_col_height (P : Profile n) (t : ℤ) (hj : ∃ j, P.zeta j < t)
    (hi : ∃ i, t ≤ P.xi i) :
    (Finset.univ.filter fun i => P.xi i < t).card + 1 ≤
      (Finset.univ.filter fun j => P.zeta j < t).card := by
  classical
  obtain ⟨j₀, hj₀⟩ := hj
  obtain ⟨i₀, hi₀⟩ := hi
  have hlastζ : P.zeta (Fin.last n) < t :=
    lt_of_le_of_lt (P.zeta_strictAnti.antitone (Fin.le_last j₀)) hj₀
  -- `i ↦ i - 1` maps `{ξ < t}` into `{ζ < t} \ {last}`
  have hpos : ∀ i : Fin (n + 1), P.xi i < t → 0 < (i : ℕ) := by
    intro i hi
    by_contra h
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h)
    rw [e] at hi
    have := P.xi_strictAnti.antitone (Fin.zero_le i₀)
    omega
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : 0 < (i : ℕ) then (⟨(i : ℕ) - 1, by omega⟩ : Fin n).castSucc else Fin.last n
  have hmap : ∀ i ∈ Finset.univ.filter (fun i => P.xi i < t),
      f i ∈ (Finset.univ.filter fun j => P.zeta j < t).erase (Fin.last n) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hip := hpos i hi
    simp only [f, dite_eq_left hip, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Fin.castSucc_ne_last _, ?_⟩
    have hg := P.xi_succ_sub_zeta_castSucc ⟨(i : ℕ) - 1, by omega⟩
    have e : (⟨(i : ℕ) - 1, by omega⟩ : Fin n).succ = i := Fin.ext (by simp; omega)
    rw [e] at hg
    omega
  have hinj : Set.InjOn f (Finset.univ.filter (fun i => P.xi i < t) : Set (Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have ha' := hpos a ha
    have hb' := hpos b hb
    simp only [f, dite_eq_left ha', dite_eq_left hb'] at hab
    exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
  have h1 := Finset.card_le_card_of_injOn f hmap hinj
  have h2 := Finset.card_erase_of_mem (show Fin.last n ∈
    Finset.univ.filter (fun j => P.zeta j < t) by simp [hlastζ])
  have h3 : 0 < (Finset.univ.filter fun j => P.zeta j < t).card :=
    Finset.card_pos.mpr ⟨Fin.last n, by simp [hlastζ]⟩
  omega

theorem profile_feasible (P : Profile n) (i : Fin (n + 1)) : P.zeta i ≤ P.xi i := by
  have := P.xi_sub_zeta i; omega

theorem schur_eq_jt (P : Profile n) : P.schur = (jtMatrix P.xi P.zeta).det := rfl

/-- Row parity of a surviving replacement of a profile. -/
def RowsEven (P : Profile n) (q : ℕ) : Prop :=
  ∀ r : Fin (n + 1), 0 ≤ P.xi r - q → (∀ i, P.xi i ≠ P.xi r - q) →
    Even ((Finset.univ.filter fun i => P.xi r - q < P.xi i ∧ P.xi i < P.xi r).card +
      (Finset.univ.filter fun j => P.xi r - q ≤ P.zeta j ∧ P.zeta j < P.xi r).card)

/-- Column parity of a surviving replacement of a profile. -/
def ColsEven (P : Profile n) (q : ℕ) : Prop :=
  ∀ c : Fin (n + 1), (∃ i, P.zeta c + q ≤ P.xi i) → (∀ j, P.zeta j ≠ P.zeta c + q) →
    Even ((Finset.univ.filter fun j => P.zeta c < P.zeta j ∧ P.zeta j < P.zeta c + q).card +
      (Finset.univ.filter fun i => P.zeta c < P.xi i ∧ P.xi i ≤ P.zeta c + q).card)

/-- Relative sign times weight of every surviving replacement is nonpositive. -/
def ShiftsWeighted (P : Profile n) (q : ℕ) (rStar τ : ℤ) : Prop :=
  (∀ r : Fin (n + 1), 0 ≤ P.xi r - q → (∀ i, P.xi i ≠ P.xi r - q) →
    (-1 : ℤ) ^ ((Finset.univ.filter fun i => P.xi r - q < P.xi i ∧ P.xi i < P.xi r).card +
      (Finset.univ.filter fun j => P.xi r - q ≤ P.zeta j ∧ P.zeta j < P.xi r).card) *
        (P.xi r - q - rStar) ≤ 0) ∧
  ∀ c : Fin (n + 1), (∃ i, P.zeta c + q ≤ P.xi i) → (∀ j, P.zeta j ≠ P.zeta c + q) →
    (-1 : ℤ) ^ ((Finset.univ.filter fun j => P.zeta c < P.zeta j ∧ P.zeta j < P.zeta c + q).card +
      (Finset.univ.filter fun i => P.zeta c < P.xi i ∧ P.xi i ≤ P.zeta c + q).card) *
        (τ - P.zeta c) ≤ 0

section Words

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

theorem wordB_eq_ind {k : ℤ} (h1 : 1 ≤ k) (h2 : k < span S) :
    wordB S k = if ∃ i, (cellProfile S).2.xi i = k then 1 else 0 := by
  rw [(word_eq_cells hS h1 h2).2, wordB_cells_eq _ h1 (by rw [← span_eq_xi_zero hS]; exact h2)]

theorem wordA_eq_ind {k : ℤ} (h1 : 1 ≤ k) (h2 : k < span S) :
    wordA S k = if ∃ j, (cellProfile S).2.zeta j = k then 1 else 0 := by
  rw [(word_eq_cells hS h1 h2).1, wordA_cells_eq _ h1 (by rw [← span_eq_xi_zero hS]; exact h2)]

/-- **Mixed state `10`.**  A row Hall zero with every surviving row replacement of positive relative
sign gives `B_{k+q} ≤ B_k`. -/
theorem rows_inclusion {q : ℕ} (hq : 0 < q)
    (h0 : Response.hallDer q (cellProfile S).2.schur = 0) (hs : RowsEven (cellProfile S).2 q)
    {k : ℕ} (hk : 1 ≤ k) (hkq : k + q < span S) :
    wordB S ((k + q : ℕ) : ℤ) ≤ wordB S (k : ℤ) := by
  set P := (cellProfile S).2
  have hno := row_hall_no_survivor P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti
    (profile_feasible P) P.zeta_nonneg (profile_row_height P) hq h0 hs
  rw [wordB_eq_ind hS (by push_cast; omega) (by push_cast; omega),
    wordB_eq_ind hS (by omega) (by omega)]
  split_ifs with ha hb hb <;> try omega
  obtain ⟨r, hr⟩ := ha
  obtain ⟨i, hi⟩ := hno r (by rw [hr]; push_cast; omega)
  exact absurd ⟨i, by rw [hi, hr]; push_cast; ring⟩ hb

/-- **Mixed state `01`.**  A column Hall zero with every surviving column replacement of positive
relative sign gives `A_k ≤ A_{k+q}`. -/
theorem cols_inclusion {q : ℕ} (hq : 0 < q)
    (h0 : Response.hallDer q (cellProfile S).2.schur = 0) (hs : ColsEven (cellProfile S).2 q)
    {k : ℕ} (hk : 1 ≤ k) (hkq : k + q < span S) :
    wordA S (k : ℤ) ≤ wordA S ((k + q : ℕ) : ℤ) := by
  set P := (cellProfile S).2
  have hno := col_hall_no_survivor P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti
    (profile_feasible P) (profile_col_height P) hq h0 hs
  have hx0 : (span S : ℤ) = P.xi 0 := span_eq_xi_zero hS
  rw [wordA_eq_ind hS (by omega) (by omega),
    wordA_eq_ind hS (by push_cast; omega) (by push_cast; omega)]
  split_ifs with ha hb hb <;> try omega
  obtain ⟨c, hc⟩ := ha
  obtain ⟨j, hj⟩ := hno c ⟨0, by rw [hc, ← hx0]; omega⟩
  exact absurd ⟨j, by rw [hj, hc]; push_cast; ring⟩ hb

/-- **Ordinary case.**  The clocked zero with every surviving summand of one sign gives
`B_{k+q} ≤ B_k` whenever `k + q < r_* + q`. -/
theorem ordinary_rows_inclusion {q : ℕ} (hq : 0 < q) {rStar τ : ℤ}
    (h0 : clockDer q ((rStar - τ : ℤ) : ℚ) (cellProfile S).2.schur = 0)
    (hs : ShiftsWeighted (cellProfile S).2 q rStar τ)
    {k : ℕ} (hk : 1 ≤ k) (hkq : k + q < span S) (hkr : (k : ℤ) < rStar) :
    wordB S ((k + q : ℕ) : ℤ) ≤ wordB S (k : ℤ) := by
  set P := (cellProfile S).2
  obtain ⟨hR, -⟩ := ordinary_no_weighted_survivor P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti
    (profile_feasible P) P.zeta_nonneg (profile_row_height P) (profile_col_height P) hq rStar τ
    h0 hs.1 hs.2
  rw [wordB_eq_ind hS (by push_cast; omega) (by push_cast; omega),
    wordB_eq_ind hS (by omega) (by omega)]
  split_ifs with ha hb hb <;> try omega
  obtain ⟨r, hr⟩ := ha
  exfalso
  have hw := hR r (by rw [hr]; push_cast; omega)
    (fun i hi => hb ⟨i, by rw [hi, hr]; push_cast; ring⟩)
  rw [hr] at hw
  push_cast at hw
  omega

end Words

/-- What `tab:cap-signs`, `eq:private-weights`, `thm:end-filter` and `prop:clocks` supply to the
closing sign argument of `thm:scalar-synchronization`, on the full beta lists of the original
source `F` at the smaller period `q = B g`: a row Hall zero with every surviving row replacement of
positive relative sign (mixed state `10`), a column Hall zero with every surviving column
replacement of positive relative sign (mixed state `01`), or the ordinary clocked zero at
`λ = r_* - τ`, with
`r_* + q ≥ L g` and `τ ≤ c`, and every surviving weighted summand of one sign, read on `F` or, for a
negative original clock, on the whole antitransposition of `F` (the positive-clock normalization of
`prop:clocks`). -/
def ShiftSumSigns : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    (Response.hallDer (B * g) (cellProfile F).2.schur = 0 ∧ RowsEven (cellProfile F).2 (B * g)) ∨
    (Response.hallDer (B * g) (cellProfile F).2.schur = 0 ∧ ColsEven (cellProfile F).2 (B * g)) ∨
    (∃ rStar τ : ℤ, ((L * g : ℕ) : ℤ) ≤ rStar + (B * g : ℕ) ∧ τ ≤ r ∧
      clockDer (B * g) ((rStar - τ : ℤ) : ℚ) (cellProfile F).2.schur = 0 ∧
      ShiftsWeighted (cellProfile F).2 (B * g) rStar τ) ∨
    ∃ rStar τ : ℤ, ((L * g : ℕ) : ℤ) ≤ rStar + (B * g : ℕ) ∧ τ ≤ r ∧
      clockDer (B * g) ((rStar - τ : ℤ) : ℚ) (cellProfile (antitranspose F)).2.schur = 0 ∧
      ShiftsWeighted (cellProfile (antitranspose F)).2 (B * g) rStar τ

/-- **The closing sign argument of `thm:scalar-synchronization`.** -/
theorem oneWordSynchronization_of_signs (h : ShiftSumSigns) : OneWordSynchronization := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hq : 0 < B * g := Nat.mul_pos (by omega) (by omega)
  have hlt : ∀ k : ℕ, k + B * g < L * g → k + B * g < span F := fun k hk => by omega
  rcases h c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg with ⟨h0, hs⟩ | ⟨h0, hs⟩ |
    ⟨rStar, τ, hrs, -, h0, hs⟩ | ⟨rStar, τ, hrs, -, h0, hs⟩
  · exact Or.inl fun k hk hkq => rows_inclusion hFc hq h0 hs (by omega) (hlt k hkq)
  · exact Or.inr (Or.inr (Or.inr fun k hk hkq =>
      cols_inclusion hFc hq h0 hs (by omega) (hlt k hkq)))
  · exact Or.inl fun k hk hkq => ordinary_rows_inclusion hFc hq h0 hs (by omega) (hlt k hkq)
      (by push_cast at hrs ⊢; omega)
  · -- on the antitransposition, `B'_k = 1 - A_k`
    have hAc := isConnectedSkew_antitranspose hFc
    have hsA : span (antitranspose F) = span F := span_antitranspose
    refine Or.inr (Or.inr (Or.inr fun k hk hkq => ?_))
    have hkF := hlt k hkq
    have hkL : ((k : ℕ) : ℤ) + ((B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by exact_mod_cast hkq
    have h1 := ordinary_rows_inclusion hAc hq h0 hs (k := k) (by omega) (by rw [hsA]; exact hkF)
      (by push_cast at hrs hkL ⊢; omega)
    rw [wordB_antitranspose hFc (by push_cast; omega) (by push_cast; omega),
      wordB_antitranspose hFc (by omega) (by omega)] at h1
    linarith

/-- **`thm:main`**, with the scalar synchronization reduced to the signs of the shift sums. -/
theorem period_rigidity_shiftSigns (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hSg : ShiftSumSigns)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_oneWord hRC hNL hEmp hZ1 hZ2 hTwo hOne hSync
    (oneWordSynchronization_of_signs hSg) hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
