/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropPostHeadInteriorArm
import SkewExistenceAyb.OriginalStop.PrimaryColumn
import SkewExistenceAyb.OneShort.NoDropPhysicalLists

/-! The common physical gauge on fitted shorter-list samples. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff)

/-- On the same `CaseA` normalization, the *common composite* gauge is trivial through the
fitted grades below `Q`, so each such changed Y sample is the corresponding raw physical sample.
This uses neither the auxiliary stopping substitution nor a claimed value of the stable divisor. -/
theorem caseA_common_gauge_fitted_undo {F B : Diagram} {N m n Q t q₀ : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (FM : FirstMarkBelow N) (OB : OrientedBelow N) (pair : IsNonrotationPair F B)
    (mN : m < N) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q) :
    ∃ Ψ : PowerSeries HField, PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j) ∧
      (∀ k, 1 ≤ k → k ≤ Q → coeff k Ψ = if k = 1 then 1 else 0) ∧
      ∀ u < Q, ∀ i j, i + j = n + u →
        substXY φ Y' i j = ent h.turn.xM i j := by
  have Q0 := data.lag_pos
  have double := data.double
  have rows := caseA_physical_rows_through_lag FM OB pair mN nm lose data interior ch low h0 h1
    gcd norm empty
  obtain ⟨χ, χ0, χ1, chX, chY⟩ := OriginalStop.changed_subst_both ch
  let Ψ := PowerSeries.subst φ χ
  have Xeq : X' = substXY χ (ent h.xM) := funext fun i => funext fun j => chX i j
  have Yeq : Y' = substXY χ (ent h.turn.xM) := funext fun i => funext fun j => chY i j
  have compX : ∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j := by
    intro i j
    rw [Xeq, substXY_comp h0 χ0]
  have compY : ∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j := by
    intro i j
    rw [Yeq, substXY_comp h0 χ0]
  have powers : ∀ i b, powC Ψ i b = ∑ p ∈ range (i + 1), powC φ i p * powC χ p b :=
    powC_subst h0
  have Ψ0 : PowerSeries.constantCoeff Ψ = 0 := by
    have e := powers 0 1
    rw [sum_range_one, show powC χ 0 1 = 0 from powC_of_lt χ0 (by omega), mul_zero] at e
    rwa [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
  have Ψ1 : coeff 1 Ψ = 1 := by
    have e := powers 1 1
    rw [sum_range_succ, sum_range_one, show powC χ 0 1 = 0 from powC_of_lt χ0 (by omega),
      mul_zero, zero_add, powC_self h0 h1, one_mul] at e
    simp only [powC, pow_one] at e
    rw [e, χ1]
  have Qm : Q ∣ m := by
    obtain ⟨p, w, W, L, _⟩ := exists_leadingData data
    have pQ : p = Q := by
      have e := L.gen.symm.trans gcd
      have h₁ : (p : ℤ) ∈ AddSubgroup.zmultiples (Q : ℤ) := e ▸ AddSubgroup.mem_zmultiples _
      have h₂ : (Q : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := e.symm ▸ AddSubgroup.mem_zmultiples _
      rw [Int.mem_zmultiples_iff] at h₁ h₂
      exact Nat.dvd_antisymm (by exact_mod_cast h₂) (by exact_mod_cast h₁)
    exact pQ ▸ L.p_dvd
  have period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i := by
    intro i im ne
    have s : (i : ℤ) ∈ Function.support (intList (diagList (ent h.xM) m)) := by
      rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast,
        diagList, ite_eq_left im]
      exact ne
    have mem := AddSubgroup.subset_closure s
    rw [gcd, SetLike.mem_coe, Int.mem_zmultiples_iff] at mem
    exact_mod_cast mem
  have belowX : ∀ i j, i + j < m → ent h.xM i j = 0 := fun i j lt =>
    data.vX i j (by omega) (by omega) lt
  have belowY : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j lt =>
    data.vY i j (by omega) (by omega) lt
  have active : ent h.xM (m - Q) Q ≠ 0 := by
    rw [h.ent_skew]
    exact neg_ne_zero.mpr data.activeX
  have grid : ∀ u, 0 < u → u ≤ Q - 1 → ent h.xM (m - Q - u) (Q + u) = 0 := by
    intro u u0 uQ
    by_contra nz
    have dv := period (m - Q - u) (by omega)
      (by rwa [show m - (m - Q - u) = Q + u by omega])
    have du := Nat.dvd_sub (Nat.dvd_sub Qm dvd_rfl) dv
    rw [show m - Q - (m - Q - u) = u by omega] at du
    have := Nat.le_of_dvd u0 du
    omega
  have phys : ∀ u, 0 < u → u ≤ Q - 1 → ent h.xM (m - Q) (Q + u) = 0 := by
    intro u u0 uQ
    rw [h.ent_skew, rows u u0 (by omega) (m - Q) (by omega), neg_zero]
  have Ψnorm : ∀ u, 0 < u → u ≤ Q - 1 → substXY Ψ (ent h.xM) (m - Q) (Q + u) = 0 := by
    intro u u0 uQ
    rw [← compX]
    exact norm u u0 (by omega)
  have trivial := trivial_of_normalized Ψ0 Ψ1 (m := m) (Q := Q) (c := Q - 1)
    (by omega) (by omega) belowX active grid phys Ψnorm
  refine ⟨Ψ, Ψ0, Ψ1, compX, compY, ?_, ?_⟩
  · intro k k0 kQ
    exact trivial k k0 (by omega)
  · intro u uQ i j ij
    rw [compY]
    unfold substXY
    have zero : ∀ p q, p ≤ i → q ≤ j → p + (Q - 1) < i ∨ q + (Q - 1) < j →
        ent h.turn.xM p q = 0 := fun p q _ _ lt => belowY p q (by omega)
    have diag : ∀ i p, i ≤ p + (Q - 1) → powC Ψ i p = if i = p then 1 else 0 :=
      fun i p d => powC_near Ψ0 trivial d
    rw [sum_eq_single i, sum_eq_single j]
    · rw [diag i i (by omega), diag j j (by omega), ite_eq_left rfl, ite_eq_left rfl, one_mul,
        one_mul]
    · intro q hq ne
      rw [mem_range] at hq
      rcases lt_or_ge (q + (Q - 1)) j with d | d
      · rw [zero i q le_rfl (by omega) (Or.inr d), mul_zero]
      · rw [diag j q d, ite_eq_right (Ne.symm ne), mul_zero, zero_mul]
    · exact fun bad => absurd (mem_range.2 (by omega)) bad
    · intro p hp ne
      rw [mem_range] at hp
      refine sum_eq_zero fun q hq => ?_
      rw [mem_range] at hq
      rcases lt_or_ge (p + (Q - 1)) i with d | d
      · rw [zero p q (by omega) (by omega) (Or.inl d), mul_zero]
      · rw [diag i p d, ite_eq_right (Ne.symm ne), zero_mul, zero_mul]
    · exact fun bad => absurd (mem_range.2 (by omega)) bad

/-- A raw `ShorterLists` producer for an explicitly matched carrier witness.  The carrier is
the same one whose matrices and profile realize the given normalized box lists; its `hd` and
`g_blank` fields supply the two facts not present in arbitrary `TopLists`. -/
theorem caseA_raw_shorter_of_carrier_with_chain {F B : Diagram} {m c n Q t q₀ d : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField}
    (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c)) (pair : IsNonrotationPair F B)
    (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q)
    (C : Carrier HField d) (Cm : C.m = m) (CH : C.H = m - n) (Cc : C.c = c)
    (_CX : C.X = X') (_CY : C.Y = Y') (CG : ∀ i : ℤ, G i = C.g i) :
    ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
      FullDiagonal.StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      ShorterLists h (m - n) b c d Fu := by
  have step : m - n + 2 * c + 3 ≤ d := by simpa only [CH, Cc] using C.hd
  have blank : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0 := by
    intro i lo hi
    rw [CG]
    apply C.g_blank i <;> simpa only [CH, Cc] using ‹_›
  obtain ⟨b, Fu, bQ, chain, width, step', db, span, reach, lists, reflect, leadPeriod,
    leadLeast, leadBlank, lowerBlank⟩ :=
      noDrop_shorter_fields_with_chain pair data c0 nm ch h0 h1 T step blank
  obtain ⟨Ψ, Ψ0, Ψ1, compX, compY, trivial, undo⟩ :=
    caseA_common_gauge_fitted_undo FM OB pair (by omega) nm lose data interior ch low h0 h1 gcd
      norm empty
  have b_le : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  refine ⟨b, Fu, bQ, chain rfl, ?_⟩
  refine
    { width := width
      step := step'
      dvd := db
      span := span
      reach := ?_
      lists := ?_
      reflect := reflect
      lead_period := leadPeriod
      lead_least := leadLeast
      lead_blank := leadBlank
      lower_blank := lowerBlank }
  · intro i j lt
    exact data.vY i j (by omega) (by omega) (by omega)
  · intro u ub i i0 fit1 fit2 exc iN
    have total : i + (m + c + u - (m - n + c) - i) = n + u := by omega
    rw [← undo u (by omega) i _ total]
    exact lists u ub i i0 fit1 fit2 exc iN

/-- The raw shorter lists, projected from the same selected stable chain. -/
theorem caseA_raw_shorter_of_carrier {F B : Diagram} {m c n Q t q₀ d : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField}
    (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c)) (pair : IsNonrotationPair F B)
    (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q)
    (C : Carrier HField d) (Cm : C.m = m) (CH : C.H = m - n) (Cc : C.c = c)
    (CX : C.X = X') (CY : C.Y = Y') (CG : ∀ i : ℤ, G i = C.g i) :
    ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧ ShorterLists h (m - n) b c d Fu := by
  obtain ⟨b, Fu, bQ, _, SL⟩ :=
    caseA_raw_shorter_of_carrier_with_chain FM OB pair c0 nm lose data interior ch low h0 h1
      gcd norm T empty C Cm CH Cc CX CY CG
  exact ⟨b, Fu, bQ, SL⟩

/-- The first positive-grade period on raw physical samples, in the `CaseA` branch. This
does not assert that the eventual stable step is `Q`. -/
theorem caseA_first_raw_box_period {F B : Diagram} {N m n Q t q₀ d : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField}
    (FM : FirstMarkBelow N) (OB : OrientedBelow N) (pair : IsNonrotationPair F B)
    (mN : m < N) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q)
    (Q1 : 1 < Q) {i : ℕ} (iQ : i + Q ≤ m)
    (fit0 : m - n ≤ i + 1) (fit1 : i + Q + 1 ≤ m + (m - n))
    (exc : m - n = 1 → ¬Q ∣ i) :
    ent h.turn.xM (m - (i + Q)) (i + Q + 1 - (m - n)) =
      ent h.turn.xM (m - i) (i + 1 - (m - n)) := by
  obtain ⟨Ψ, Ψ0, Ψ1, compX, compY, trivial, undo⟩ :=
    caseA_common_gauge_fitted_undo FM OB pair mN nm lose data interior ch low h0 h1 gcd norm empty
  have per := (T.caseA_period empty 1 (by omega) (by exact_mod_cast Q1)).1 (i : ℤ)
    (fun h => by
      have H1 : m - n = 1 := by exact_mod_cast h.symm
      have nd := exc H1
      exact fun di => nd (by exact_mod_cast di))
    (by omega) (by omega) (by omega)
  have box0 : boxY Y' m φ (m - n) 1 (i : ℤ) =
      substXY φ Y' (m - i) (i + 1 - (m - n)) := by
    rw [boxY, ite_eq_left (by omega)]
    simp only [Nat.cast_one]
    rw [show ((m : ℤ) - i).toNat = m - i by omega,
      show ((i : ℤ) + 1 - (m - n : ℕ)).toNat = i + 1 - (m - n) by omega]
  have box1 : boxY Y' m φ (m - n) 1 ((i : ℤ) + Q) =
      substXY φ Y' (m - (i + Q)) (i + Q + 1 - (m - n)) := by
    rw [boxY, ite_eq_left (by omega)]
    simp only [Nat.cast_one]
    rw [show ((m : ℤ) - ((i : ℤ) + Q)).toNat = m - (i + Q) by omega,
      show (((i : ℤ) + Q) + 1 - (m - n : ℕ)).toNat = i + Q + 1 - (m - n) by omega]
  rw [box1, box0, undo 1 (by omega) _ _ (by omega), undo 1 (by omega) _ _ (by omega)] at per
  exact per

end SkewExistenceAyb.OneShort
