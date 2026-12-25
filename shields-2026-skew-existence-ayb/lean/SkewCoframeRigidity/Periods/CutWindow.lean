/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/CutWindow.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.CutBridge
import SkewCoframeRigidity.Periods.GenericAlphabet
import SkewCoframeRigidity.Exchange.Distinct

/-!
# The window of changed flags in a coequal comparison

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sc:coequal-cut-window`).

In a nonliteral coequal comparison with `q = min Σ`, the last common height-one cut before the first
differing flag is `q - 1`, the first common height-one cut at or after the last differing flag is
`M - q`, and every differing flag lies in `[q, M - q]`.  The left cut is `sc:last-common-cut` at the
generic point; the right cut is the same statement for the half-turned comparison, whose `β` is
`β⁻¹` and whose heights are the reflected heights.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  SkewCoframeRigidity.RowCap SkewCoframeRigidity.LastCut

variable {n : ℕ} {S : Setting n}

theorem normalized_of_col_last {D : BetaDiagram (n + 1)} (h : D.col (Fin.last n) = 0) :
    D.Normalized := fun _ => h

/-- Distinct diagrams have flag lists that differ at some label. -/
theorem distinct_of_ne {A B : BetaDiagram (n + 1)} (h : A ≠ B) : Distinct A B := by
  by_contra hd
  apply h
  have hall : ∀ k : ℤ, (HasRow A k ↔ HasRow B k) ∧ (HasCol A k ↔ HasCol B k) := by
    intro k
    by_contra hk
    exact hd ⟨k, by unfold FlagsDiffer; tauto⟩
  have hrow : A.row = B.row := by
    refine (StrictAnti.range_inj_of_wellFoundedGT A.row_strictAnti B.row_strictAnti).1 ?_
    ext k
    simpa [HasRow, Set.mem_range] using (hall k).1
  have hcol : A.col = B.col := by
    refine (StrictAnti.range_inj_of_wellFoundedGT A.col_strictAnti B.col_strictAnti).1 ?_
    ext k
    simpa [HasCol, Set.mem_range] using (hall k).2
  cases A; cases B
  simp only at hrow hcol
  subst hrow; subst hcol; rfl

section Left

variable {E : Type*} [Field E] [CharZero E] (p : Point S E)

theorem q_eq_generic : p.q = (genericPoint S).q := by
  unfold Point.q
  rw [p.sigma_eq_generic]

/-- The left cut: the last common height-one cut before the first differing flag is `q - 1`. -/
theorem cut_left (hne : S.A ≠ S.B) {k₀ c : ℕ} (hk₀ : IsFirstDiff S.A S.B k₀)
    (hc : IsLastCut S.A S.B k₀ c) : c + 1 = p.q := by
  obtain ⟨-, h2, h3⟩ := last_common_cut S.A S.B S.connected_A S.connected_B
    (normalized_of_col_last S.normalized_A) (normalized_of_col_last S.normalized_B) S.span_B.symm
    hk₀ hc
  rw [order_phys_eq_order_beta, ← (genericPoint S).q_eq_order hne, h3] at h2
  rw [q_eq_generic p]
  exact_mod_cast h2.symm

end Left

section Reflection

variable (D : BetaDiagram (n + 1))

theorem hasRow_rotation (k : ℤ) : HasRow D.rotation k ↔ HasCol D (D.largestLabel - k) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    rw [BetaDiagram.rotation_row] at hi; omega
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    rw [BetaDiagram.rotation_row, Fin.rev_rev]; omega

theorem hasCol_rotation (k : ℤ) : HasCol D.rotation k ↔ HasRow D (D.largestLabel - k) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    rw [BetaDiagram.rotation_col] at hi; omega
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    rw [BetaDiagram.rotation_col, Fin.rev_rev]; omega

/-- The boundary height of the half-turn at `k` is the height of the diagram at `L - 1 - k`. -/
theorem height_rotation (k : ℤ) : height D.rotation k = height D (D.largestLabel - 1 - k) := by
  unfold height
  have key : ∀ f : Fin (n + 1) → ℤ,
      (Finset.univ.filter fun j : Fin (n + 1) => D.largestLabel - f j.rev ≤ k).card =
        (Finset.univ.filter fun i : Fin (n + 1) => D.largestLabel - 1 - k < f i).card := by
    intro f
    rw [Finset.card_filter, Finset.card_filter]
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
    simp only [Fin.revPerm_apply]
    by_cases h : D.largestLabel - f i.rev ≤ k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have e1 : (Finset.univ.filter fun j : Fin (n + 1) => D.rotation.col j ≤ k).card =
      (Finset.univ.filter fun i : Fin (n + 1) => D.largestLabel - 1 - k < D.row i).card := by
    have := key D.row
    simp only [BetaDiagram.rotation_col]
    convert this using 3
    ext x; simp
  have e2 : (Finset.univ.filter fun j : Fin (n + 1) => D.rotation.row j ≤ k).card =
      (Finset.univ.filter fun i : Fin (n + 1) => D.largestLabel - 1 - k < D.col i).card := by
    have := key D.col
    simp only [BetaDiagram.rotation_row]
    convert this using 3
    ext x; simp
  have c1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun i => D.row i ≤ D.largestLabel - 1 - k)
  have c2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun i => D.col i ≤ D.largestLabel - 1 - k)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at c1 c2
  rw [e1, e2]
  omega

end Reflection

section Rotated

/-- The half-turned comparison `(A*, B*)`. -/
def rotSetting (S : Setting n) : Setting n where
  A := S.A.rotation
  B := S.B.rotation
  connected_A := BetaDiagram.Connected.rotation S.connected_A
  connected_B := BetaDiagram.Connected.rotation S.connected_B
  normalized_A := BetaDiagram.rotation_col_last _ S.normalized_A
  normalized_B := BetaDiagram.rotation_col_last _ S.normalized_B
  schur_eq := by rw [BetaDiagram.schur_rotation, BetaDiagram.schur_rotation]; exact S.schur_eq

theorem rotSetting_M (S : Setting n) : (rotSetting S).M = S.M := span_rotation S.A

theorem rotSetting_ne (S : Setting n) (hne : S.A ≠ S.B) : (rotSetting S).A ≠ (rotSetting S).B := by
  intro h
  apply hne
  have := congrArg BetaDiagram.rotation h
  simpa [rotSetting] using this

variable {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- A point of the graph is a point of the half-turned graph. -/
noncomputable def rotPoint : Point (rotSetting S) E where
  h := p.h
  h_zero := p.h_zero
  indep := by rw [rotSetting_M]; exact p.indep
  graph := by
    show schurOf p.h S.A.rotation = 0
    rw [schurOf_rotation]; exact p.graph

theorem rotPoint_beta_coeff {i : ℕ} (hi : i ≤ S.M) :
    PowerSeries.coeff i (rotPoint p).beta = PowerSeries.coeff i p.beta⁻¹ := by
  obtain ⟨-, -, -, h4⟩ := inclusive_exchange p
  have hA : PowerSeries.constantCoeff (p.U S.A.rotation : PowerSeries E) ≠ 0 :=
    p.constantCoeff_ne_zero_U _
  have hbeta : (rotPoint p).beta = (p.U S.B.rotation : PowerSeries E) *
      (p.U S.A.rotation : PowerSeries E)⁻¹ := rfl
  rw [hbeta]
  have e1 : PowerSeries.coeff i ((p.U S.B.rotation : PowerSeries E) *
      (p.U S.A.rotation : PowerSeries E)⁻¹) =
      PowerSeries.coeff i ((p.beta⁻¹ * (p.U S.A.rotation : PowerSeries E)) *
        (p.U S.A.rotation : PowerSeries E)⁻¹) := by
    refine coeff_mul_congr _ _ _ i (fun k hk => ?_)
    rw [Polynomial.coeff_coe]
    exact h4 k (by omega)
  rw [e1, mul_assoc, PowerSeries.mul_inv_cancel _ hA, mul_one]

theorem inv_beta_coeff (hne : p.sigma.Nonempty) :
    (∀ i < p.q, PowerSeries.coeff i (p.beta⁻¹ - 1) = 0) ∧
      PowerSeries.coeff p.q (p.beta⁻¹ - 1) = - PowerSeries.coeff p.q p.beta := by
  have hc : PowerSeries.constantCoeff p.beta⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, p.constantCoeff_beta]; simp
  have hΔ : ∀ j < p.q, PowerSeries.coeff j (p.beta - 1) = 0 := by
    intro j hj
    rw [map_sub, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, p.constantCoeff_beta]; simp
    · rw [if_neg hj1.ne', sub_zero]
      exact coeff_beta_eq_zero_of_lt p hne hj hj1
  obtain ⟨h1, h2⟩ := coeff_mul_of_lt p.beta⁻¹ (p.beta - 1) hc hΔ
  have e : p.beta⁻¹ - 1 = -(p.beta⁻¹ * (p.beta - 1)) := by
    have hb : p.beta⁻¹ * p.beta = 1 :=
      PowerSeries.inv_mul_cancel _ (by rw [p.constantCoeff_beta]; exact one_ne_zero)
    linear_combination hb
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [e, map_neg, h1 i hi, neg_zero]
  · rw [e, map_neg, h2, map_sub, PowerSeries.coeff_one, if_neg (by have := q_pos p hne; omega),
      sub_zero]

/-- The half-turned comparison has the same `q`. -/
theorem rotPoint_q (hne : S.A ≠ S.B) : (rotPoint p).q = p.q := by
  have hn := p.sigma_nonempty_of_ne hne
  have hq := (rotPoint p).q_eq_order (rotSetting_ne S hne)
  have hqM : p.q < S.M := p.q_lt_M hn
  obtain ⟨h1, h2⟩ := inv_beta_coeff p hn
  have hco : ∀ i ≤ S.M, PowerSeries.coeff i ((rotPoint p).beta - 1) =
      PowerSeries.coeff i (p.beta⁻¹ - 1) := by
    intro i hi
    rw [map_sub, map_sub, rotPoint_beta_coeff p hi]
  have hord : PowerSeries.order ((rotPoint p).beta - 1) = (p.q : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hco _ hqM.le, h2]
      exact neg_ne_zero.2 (coeff_beta_q_ne_zero p hn)
    · rw [hco _ (by omega), h1 i hi]
  rw [hord] at hq
  exact_mod_cast hq

end Rotated

section Window

/-- The last position at which the flags differ. -/
def IsLastDiff {m m' : ℕ} (A : BetaDiagram m) (B : BetaDiagram m') (k₁ : ℕ) : Prop :=
  FlagsDiffer A B k₁ ∧ ∀ k : ℕ, k₁ < k → ¬ FlagsDiffer A B k

/-- `c` is the first position at or after `k₁` at which the common height is one. -/
def IsFirstCutFrom {m m' : ℕ} (A : BetaDiagram m) (B : BetaDiagram m') (k₁ c : ℕ) : Prop :=
  k₁ ≤ c ∧ CommonHeightOne A B c ∧ ∀ k : ℕ, k₁ ≤ k → k < c → ¬ CommonHeightOne A B k

theorem largestLabel_of_member {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    D.largestLabel = S.M := by
  have h1 := hD.span_eq
  have h2 := D.largestLabel_pos
  unfold span at h1
  omega

theorem flagsDiffer_rotation {k : ℤ} :
    FlagsDiffer (rotSetting S).A (rotSetting S).B k ↔ FlagsDiffer S.A S.B ((S.M : ℤ) - k) := by
  have hA := largestLabel_of_member (S := S) (Or.inl rfl)
  have hB := largestLabel_of_member (S := S) (Or.inr rfl)
  change FlagsDiffer S.A.rotation S.B.rotation k ↔ _
  unfold FlagsDiffer
  rw [hasRow_rotation S.A, hasRow_rotation S.B, hasCol_rotation S.A, hasCol_rotation S.B, hA, hB]
  tauto

theorem not_flagsDiffer_of_gt {k : ℤ} (hk : (S.M : ℤ) < k) : ¬ FlagsDiffer S.A S.B k := by
  have hAr := fun i => row_le_of_member' (S := S) (Or.inl rfl) i
  have hBr := fun i => row_le_of_member' (S := S) (Or.inr rfl) i
  have hAc := fun j => col_le_of_member (S := S) (Or.inl rfl) j
  have hBc := fun j => col_le_of_member (S := S) (Or.inr rfl) j
  unfold FlagsDiffer
  push Not
  refine ⟨⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩, ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
  · have := hAr i; omega
  · have := hBr i; omega
  · have := hAc i; omega
  · have := hBc i; omega

theorem not_flagsDiffer_of_neg {k : ℤ} (hk : k < 0) : ¬ FlagsDiffer S.A S.B k := by
  unfold FlagsDiffer
  push Not
  refine ⟨⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩, ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
  · have := member_row_nonneg (S := S) (Or.inl rfl) i; omega
  · have := member_row_nonneg (S := S) (Or.inr rfl) i; omega
  · have := col_nonneg_of_member (S := S) (Or.inl rfl) i; omega
  · have := col_nonneg_of_member (S := S) (Or.inr rfl) i; omega

theorem commonHeightOne_rotation {j : ℕ} (hj : j < S.M) :
    CommonHeightOne (rotSetting S).A (rotSetting S).B j ↔
      CommonHeightOne S.A S.B (S.M - 1 - j) := by
  have hA := largestLabel_of_member (S := S) (Or.inl rfl)
  have hB := largestLabel_of_member (S := S) (Or.inr rfl)
  change CommonHeightOne S.A.rotation S.B.rotation j ↔ _
  unfold CommonHeightOne
  rw [height_rotation S.A, height_rotation S.B, hA, hB]
  have : ((S.M - 1 - j : ℕ) : ℤ) = (S.M : ℤ) - 1 - j := by omega
  rw [this]

variable {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- The half-turned data: for a last differing flag `k₁` of `(A, B)`, the position `M - k₁` is the
first differing flag of `(A*, B*)`, and the last cut before it is `q - 1`. -/
theorem rot_data (hne : S.A ≠ S.B) {k₁ : ℕ} (hk : IsLastDiff S.A S.B k₁) :
    k₁ ≤ S.M ∧ IsFirstDiff (rotSetting S).A (rotSetting S).B (S.M - k₁) ∧
      ∃ c, IsLastCut (rotSetting S).A (rotSetting S).B (S.M - k₁) c ∧ c + 1 = p.q := by
  have hk1M : k₁ ≤ S.M := by
    by_contra h
    exact not_flagsDiffer_of_gt (S := S) (k := (k₁ : ℤ)) (by omega) hk.1
  have hfd : IsFirstDiff (rotSetting S).A (rotSetting S).B (S.M - k₁) := by
    refine ⟨?_, fun k hk' => ?_⟩
    · rw [flagsDiffer_rotation (S := S), show (S.M : ℤ) - ((S.M - k₁ : ℕ) : ℤ) = k₁ by omega]
      exact hk.1
    · intro hd
      rw [flagsDiffer_rotation (S := S)] at hd
      exact hk.2 (S.M - k) (by omega) (by
        rw [show (((S.M - k : ℕ)) : ℤ) = (S.M : ℤ) - k by omega]; exact hd)
  have hAn := normalized_of_col_last (rotSetting S).normalized_A
  have hBn := normalized_of_col_last (rotSetting S).normalized_B
  obtain ⟨c, hc⟩ := exists_isLastCut (rotSetting S).connected_A (rotSetting S).connected_B hAn hBn hfd
  refine ⟨hk1M, hfd, c, hc, ?_⟩
  have := cut_left (rotPoint p) (rotSetting_ne S hne) hfd hc
  rw [rotPoint_q p hne] at this
  exact this

/-- `sc:coequal-cut-window` for a nonliteral comparison (the form proved first; see
`coequal_cut_window`). -/
theorem coequal_cut_window_of_ne (hne : S.A ≠ S.B) :
    (∃ k₀ c, IsFirstDiff S.A S.B k₀ ∧ IsLastCut S.A S.B k₀ c) ∧
    (∀ k₀ c, IsFirstDiff S.A S.B k₀ → IsLastCut S.A S.B k₀ c → c + 1 = p.q) ∧
    (∃ k₁ c, IsLastDiff S.A S.B k₁ ∧ IsFirstCutFrom S.A S.B k₁ c) ∧
    (∀ k₁ c, IsLastDiff S.A S.B k₁ → IsFirstCutFrom S.A S.B k₁ c → c + p.q = S.M) ∧
    (∀ k : ℕ, FlagsDiffer S.A S.B k → p.q ≤ k ∧ k + p.q ≤ S.M) := by
  have hn := p.sigma_nonempty_of_ne hne
  have hqM : p.q < S.M := p.q_lt_M hn
  have hqpos := q_pos p hn
  have hAn := normalized_of_col_last S.normalized_A
  have hBn := normalized_of_col_last S.normalized_B
  -- a first differing flag and its cut
  obtain ⟨k₀, hk₀⟩ := exists_isFirstDiff hAn hBn (distinct_of_ne hne)
  obtain ⟨c₀, hc₀⟩ := exists_isLastCut S.connected_A S.connected_B hAn hBn hk₀
  have hc₀q := cut_left p hne hk₀ hc₀
  -- a last differing flag of (A, B): the reflection of the first differing flag of (A*, B*)
  obtain ⟨k₀', hk₀'⟩ := exists_isFirstDiff (normalized_of_col_last (rotSetting S).normalized_A)
    (normalized_of_col_last (rotSetting S).normalized_B) (distinct_of_ne (rotSetting_ne S hne))
  have hk₀'M : k₀' ≤ S.M := by
    by_contra h
    have := hk₀'.1
    rw [flagsDiffer_rotation (S := S)] at this
    exact not_flagsDiffer_of_neg (S := S) (k := (S.M : ℤ) - k₀') (by omega) this
  have hlast : IsLastDiff S.A S.B (S.M - k₀') := by
    refine ⟨?_, fun k hk => fun hd => ?_⟩
    · have := hk₀'.1
      rw [flagsDiffer_rotation (S := S)] at this
      rwa [show (((S.M - k₀' : ℕ)) : ℤ) = (S.M : ℤ) - k₀' by omega]
    · have hkM : k ≤ S.M := by
        by_contra h
        exact not_flagsDiffer_of_gt (S := S) (k := (k : ℤ)) (by omega) hd
      have := (flagsDiffer_rotation (S := S) (k := ((S.M - k : ℕ) : ℤ))).2 (by
        rw [show (S.M : ℤ) - ((S.M - k : ℕ) : ℤ) = k by omega]; exact hd)
      exact hk₀'.2 (S.M - k) (by omega) this
  obtain ⟨c', hc'⟩ := exists_isLastCut (rotSetting S).connected_A (rotSetting S).connected_B
    (normalized_of_col_last (rotSetting S).normalized_A)
    (normalized_of_col_last (rotSetting S).normalized_B) hk₀'
  have hc'q : c' + 1 = p.q := by
    have := cut_left (rotPoint p) (rotSetting_ne S hne) hk₀' hc'
    rwa [rotPoint_q p hne] at this
  refine ⟨⟨k₀, c₀, hk₀, hc₀⟩, fun k₀ c h1 h2 => cut_left p hne h1 h2, ?_, ?_, ?_⟩
  · -- existence of the right cut
    refine ⟨S.M - k₀', S.M - 1 - c', hlast, ?_⟩
    have hcM : c' < k₀' := hc'.1
    have hdata := hc'.2.1
    refine ⟨by omega, ?_, fun k hk1 hk2 => fun hch => ?_⟩
    · exact (commonHeightOne_rotation (S := S) (j := c') (by omega)).1 hdata
    · have := (commonHeightOne_rotation (S := S) (j := S.M - 1 - k) (by omega)).2 (by
        rw [show S.M - 1 - (S.M - 1 - k) = k by omega]; exact hch)
      exact hc'.2.2 (S.M - 1 - k) (by omega) (by omega) this
  · -- the right cut is `M - q`
    intro k₁ c hk₁ hcut
    obtain ⟨hk1M, hfd, c', hc', hc'q⟩ := rot_data p hne hk₁
    have hcM : c' < S.M - k₁ := hc'.1
    have hexist : IsFirstCutFrom S.A S.B k₁ (S.M - 1 - c') := by
      refine ⟨by omega, ?_, fun k hk1 hk2 => fun hch => ?_⟩
      · exact (commonHeightOne_rotation (S := S) (j := c') (by omega)).1 hc'.2.1
      · have := (commonHeightOne_rotation (S := S) (j := S.M - 1 - k) (by omega)).2 (by
          rw [show S.M - 1 - (S.M - 1 - k) = k by omega]; exact hch)
        exact hc'.2.2 (S.M - 1 - k) (by omega) (by omega) this
    have heq : c = S.M - 1 - c' := by
      rcases lt_trichotomy c (S.M - 1 - c') with h | h | h
      · exact absurd hcut.2.1 (hexist.2.2 c hcut.1 h)
      · exact h
      · exact absurd hexist.2.1 (hcut.2.2 _ hexist.1 h)
    omega
  · -- the window
    intro k hk
    have hkM : k ≤ S.M := by
      by_contra h
      exact not_flagsDiffer_of_gt (S := S) (k := (k : ℤ)) (by omega) hk
    refine ⟨?_, ?_⟩
    · have : k₀ ≤ k := by
        by_contra h
        exact hk₀.2 k (by omega) hk
      have := hc₀.1
      omega
    · have hrk : FlagsDiffer (rotSetting S).A (rotSetting S).B ((S.M - k : ℕ) : ℤ) :=
        (flagsDiffer_rotation (S := S)).2 (by
          rw [show (S.M : ℤ) - ((S.M - k : ℕ) : ℤ) = k by omega]; exact hk)
      have h1 : k₀' ≤ S.M - k := by
        by_contra h
        exact hk₀'.2 (S.M - k) (by omega) hrk
      have hcut := cut_left (rotPoint p) (rotSetting_ne S hne) hk₀'
        (exists_isLastCut (rotSetting S).connected_A (rotSetting S).connected_B
          (normalized_of_col_last (rotSetting S).normalized_A)
          (normalized_of_col_last (rotSetting S).normalized_B) hk₀').choose_spec
      have hlt := (exists_isLastCut (rotSetting S).connected_A (rotSetting S).connected_B
          (normalized_of_col_last (rotSetting S).normalized_A)
          (normalized_of_col_last (rotSetting S).normalized_B) hk₀').choose_spec.1
      rw [rotPoint_q p hne] at hcut
      omega

/-- `sc:coequal-cut-window`.  With `q = min Σ`: the last common height-one cut before the first
differing flag is `q - 1`; the first common height-one cut at or after the last differing flag is
`M - q`; every differing flag lies in `[q, M - q]`; and for `A ≠ B`, `1 ≤ q` and `2 q ≤ M` (so
`q < M`).  For `A = B` no flag differs, so the first differing flag and the cuts do not exist and
the statements about them are vacuous; the existence conjuncts therefore carry `A ≠ B`. -/
theorem coequal_cut_window :
    (S.A ≠ S.B → ∃ k₀ c, IsFirstDiff S.A S.B k₀ ∧ IsLastCut S.A S.B k₀ c) ∧
    (∀ k₀ c, IsFirstDiff S.A S.B k₀ → IsLastCut S.A S.B k₀ c → c + 1 = p.q) ∧
    (S.A ≠ S.B → ∃ k₁ c, IsLastDiff S.A S.B k₁ ∧ IsFirstCutFrom S.A S.B k₁ c) ∧
    (∀ k₁ c, IsLastDiff S.A S.B k₁ → IsFirstCutFrom S.A S.B k₁ c → c + p.q = S.M) ∧
    (∀ k : ℕ, FlagsDiffer S.A S.B k → p.q ≤ k ∧ k + p.q ≤ S.M) ∧
    (S.A ≠ S.B → 1 ≤ p.q ∧ 2 * p.q ≤ S.M) := by
  by_cases hne : S.A = S.B
  · have hno : ∀ (k : ℤ), ¬ FlagsDiffer S.A S.B k := by
      intro k; rw [hne]; unfold FlagsDiffer; tauto
    refine ⟨fun h => absurd hne h, fun k₀ c h => absurd h.1 (hno _), fun h => absurd hne h,
      fun k₁ c h => absurd h.1 (hno _), fun k h => absurd h (hno _), fun h => absurd hne h⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := coequal_cut_window_of_ne p hne
    refine ⟨fun _ => h1, h2, fun _ => h3, h4, h5, fun _ => ?_⟩
    obtain ⟨k₀, c₀, hk₀, -⟩ := h1
    have := h5 k₀ hk₀.1
    exact ⟨q_pos p (p.sigma_nonempty_of_ne hne), by omega⟩

end Window

end SkewCoframeRigidity.Periods
