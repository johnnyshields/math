/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the same-composite-gauge normalization and finite substitution read are
-- adapted from OneShort.NoDropRawShorterLists.caseA_common_gauge_fitted_undo.
-- TODO-COPIED: the profile read below adapts NoDropSelectedProfileRead to the sharp
-- `u < b` gauge range; the shared proof has a stronger `u < Q` contract.
import SkewExistenceAyb.OneShort.NoDropSelectedShorterLists

/-! The reduced stable pitch pays the actual common gauge without CaseA. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff)

/-- A square through `b-1` pays the same composite gauge through degree `b` and
all raw Y samples below `b`. The square need not be CaseA. -/
theorem reduced_common_gauge_fitted_undo {F B : Diagram} {N m n Q t q₀ b : ℕ}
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
    (b0 : 0 < b) (bQ : b ≤ Q)
    (square : ∀ (u : ℕ) (i : ℤ), 0 < u → u < b → (Q : ℤ) ≤ i →
      i + u ≤ (m : ℤ) - Q → boxX X' m φ u i = 0) :
    ∃ Ψ : PowerSeries HField, PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j) ∧
      (∀ k, 1 ≤ k → k ≤ b → coeff k Ψ = if k = 1 then 1 else 0) ∧
      ∀ u < b, ∀ i j, i + j = n + u → substXY φ Y' i j = ent h.turn.xM i j := by
  have Q0 := data.lag_pos
  have double := data.double
  have rows := naturalDrive N FM OB F B pair h m n Q t q₀ mN nm lose data interior X' Y' φ ch
    low h0 h1 gcd norm (b - 1) (by omega)
    (fun u i u0 ub Qi bound => square u i u0 (by omega) Qi bound)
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
  have powers : ∀ i k, powC Ψ i k = ∑ p ∈ range (i + 1), powC φ i p * powC χ p k :=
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
  have grid : ∀ u, 0 < u → u ≤ b - 1 → ent h.xM (m - Q - u) (Q + u) = 0 := by
    intro u u0 ub
    by_contra nz
    have dv := period (m - Q - u) (by omega)
      (by rwa [show m - (m - Q - u) = Q + u by omega])
    have du := Nat.dvd_sub (Nat.dvd_sub Qm dvd_rfl) dv
    rw [show m - Q - (m - Q - u) = u by omega] at du
    have := Nat.le_of_dvd u0 du
    omega
  have phys : ∀ u, 0 < u → u ≤ b - 1 → ent h.xM (m - Q) (Q + u) = 0 := by
    intro u u0 ub
    rw [h.ent_skew, rows u u0 ub (m - Q) (by omega), neg_zero]
  have Ψnorm : ∀ u, 0 < u → u ≤ b - 1 → substXY Ψ (ent h.xM) (m - Q) (Q + u) = 0 := by
    intro u u0 ub
    rw [← compX]
    exact norm u u0 (by omega)
  have trivial := trivial_of_normalized Ψ0 Ψ1 (m := m) (Q := Q) (c := b - 1)
    (by omega) (by omega) belowX active grid phys Ψnorm
  refine ⟨Ψ, Ψ0, Ψ1, compX, compY, ?_, ?_⟩
  · intro k k0 kb
    exact trivial k k0 (by omega)
  · intro u ub i j ij
    rw [compY]
    unfold substXY
    have zero : ∀ p q, p ≤ i → q ≤ j → p + (b - 1) < i ∨ q + (b - 1) < j →
        ent h.turn.xM p q = 0 := fun p q _ _ lt => belowY p q (by omega)
    have diag : ∀ i p, i ≤ p + (b - 1) → powC Ψ i p = if i = p then 1 else 0 :=
      fun i p d => powC_near Ψ0 trivial d
    rw [sum_eq_single i, sum_eq_single j]
    · rw [diag i i (by omega), diag j j (by omega), ite_eq_left rfl, ite_eq_left rfl, one_mul,
        one_mul]
    · intro q hq ne
      rw [mem_range] at hq
      rcases lt_or_ge (q + (b - 1)) j with d | d
      · rw [zero i q le_rfl (by omega) (Or.inr d), mul_zero]
      · rw [diag j q d, ite_eq_right (Ne.symm ne), mul_zero, zero_mul]
    · exact fun bad => absurd (mem_range.2 (by omega)) bad
    · intro p hp ne
      rw [mem_range] at hp
      refine sum_eq_zero fun q hq => ?_
      rw [mem_range] at hq
      rcases lt_or_ge (p + (b - 1)) i with d | d
      · rw [zero p q (by omega) (by omega) (Or.inl d), mul_zero]
      · rw [diag i p d, ite_eq_right (Ne.symm ne), zero_mul, zero_mul]
    · exact fun bad => absurd (mem_range.2 (by omega)) bad

/-- The same cyclic profile is read from the changed box using only its actually
needed gauge range `u<b`. -/
theorem reduced_selected_positive_profile_read {F B : Diagram} {m c n Q d b Hstep : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField} {Fu : ℕ → ZMod b → HField}
    (c0 : 0 < c) (nm : n ≤ m)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (SL : ShorterLists h (m - n) b c d Fu) (bQ : b ∣ Q) (Hb : Hstep ∣ b)
    (undo : ∀ u < b, ∀ i j, i + j = n + u →
      substXY φ Y' i j = ent h.turn.xM i j) :
    ∀ u, 0 < u → u < Hstep → ∀ i : ℤ,
      (u = m - n → ¬(Hstep : ℤ) ∣ i) →
      Fu u (i : ZMod b) = boxY Y' m φ (m - n) u (((m : ℤ) - i) % Q) := by
  classical
  have Q0 : 0 < Q := by exact_mod_cast T.p_pos
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ Q0
  have b_le : b ≤ Q := Nat.le_of_dvd Q0 bQ
  have HQ : Hstep ≤ b := Nat.le_of_dvd b0 Hb
  have mQ : Q ∣ m := by exact_mod_cast T.p_dvd_N
  have mb : b ∣ m := bQ.trans mQ
  have five : 5 * Q ≤ m := by have x := T.five; exact_mod_cast x
  have Hlt : m - n < d := by exact_mod_cast T.H_lt
  have db := SL.dvd
  have d_le : d ≤ b := Nat.le_of_dvd b0 db
  intro u u0 uH i off
  have ub : u < b := by omega
  set s : ℤ := ((m : ℤ) - i) % Q with hs
  have s0 : 0 ≤ s := Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt Q0)
  have sQ : s < Q := Int.emod_lt_of_pos _ (by exact_mod_cast Q0)
  have modQ : (Q : ℤ) ∣ ((m : ℤ) - i) - s := by
    exact (Int.mod_modEq ((m : ℤ) - i) Q).dvd
  have bQZ : (b : ℤ) ∣ (Q : ℤ) := by exact_mod_cast bQ
  have modb : (b : ℤ) ∣ ((m : ℤ) - i) - s := bQZ.trans modQ
  have mbZ : (b : ℤ) ∣ (m : ℤ) := by exact_mod_cast mb
  have castS : (s : ZMod b) = -(i : ZMod b) := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub s ((m : ℤ) - i) b).2 modb
    have m0 : ((m : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 mb
    simpa only [Int.cast_sub, Int.cast_natCast, m0, zero_sub] using h
  have offS : u = m - n → ¬(b : ℤ) ∣ s := by
    intro uh sd
    apply off uh
    have bd : (b : ℤ) ∣ i := by
      have z := (mbZ.sub modb).sub sd
      convert z using 1
      ring_nf
    exact (by exact_mod_cast Hb : (Hstep : ℤ) ∣ (b : ℤ)).trans bd
  by_cases fit : (m - n : ℤ) < s + u
  · let I : ℕ := m - s.toNat
    have Is : I + s.toNat = m := by dsimp [I]; omega
    have castI : (I : ZMod b) = (i : ZMod b) := by
      have e : ((I : ℤ) : ZMod b) = (i : ZMod b) := by
        have iz : (I : ℤ) = (m : ℤ) - s := by dsimp [I]; omega
        rw [iz]
        simp only [Int.cast_sub, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 mb, zero_sub,
          castS, neg_neg]
      simpa only [Int.cast_natCast] using e
    have offI : u = m - n → ¬b ∣ I := by
      intro uh div
      have is : (I : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 div
      have ii : (i : ZMod b) = 0 := castI ▸ is
      have idiv : (b : ℤ) ∣ i := (ZMod.intCast_zmod_eq_zero_iff_dvd i b).1 ii
      exact off uh ((by exact_mod_cast Hb : (Hstep : ℤ) ∣ (b : ℤ)).trans idiv)
    have ls := SL.lists u ub I (by dsimp [I]; omega) (by omega) (by omega) offI (by omega)
    have box : boxY Y' m φ (m - n) u s =
        substXY φ Y' I (n + u - I) := by
      rw [boxY, ite_eq_left (by omega), show ((m : ℤ) - s).toNat = I by dsimp [I]; omega,
        show (s + (u : ℤ) - (m - n : ℕ)).toNat = n + u - I by dsimp [I]; omega]
    rw [undo u ub I (n + u - I) (by dsimp [I]; omega)] at box
    rw [show m + c + u - (m - n + c) - I = n + u - I by omega] at ls
    rw [box, ls, castI]
  · have zeroBox : boxY Y' m φ (m - n) u s = 0 := by
      by_contra nz
      have supp := T.y_supp u s nz
      omega
    have nzS : s = 0 → u < m - n := by
      intro zs
      have ule : u ≤ m - n := by omega
      rcases lt_or_eq_of_le ule with lt | eq
      · exact lt
      · have no := offS eq
        apply False.elim
        apply no
        rw [zs]
        exact dvd_zero _
    have blankCond : ((u : ℤ) - (m - n + c : ℕ) ≤ -s ∧ -s ≤ -1) ∨
        ((u : ℤ) - (m - n : ℕ) < -s ∧ -s ≤ c) ∨
        (u < m - n ∧ (u : ℤ) - (m - n : ℕ) ≤ -s ∧ -s ≤ 0) := by
      by_cases sz : s = 0
      · exact Or.inr (Or.inr ⟨nzS sz, by omega, by omega⟩)
      · exact Or.inl ⟨by omega, by omega⟩
    have blank := SL.lower_blank u (by omega) (-s) blankCond
      (fun uh div => offS uh (dvd_neg.mp div))
    have classEq : ((-s : ℤ) : ZMod b) = (i : ZMod b) := by
      rw [Int.cast_neg, castS, neg_neg]
    rw [classEq] at blank
    rw [zeroBox]
    exact blank

/-- The integer stable chain transfers to the raw profile with only reduced-range
gauge undo; the two profiles are the same fitted measurements. -/
theorem reduced_selected_integer_growth_to_offset {F B : Diagram} {m c n Q d b : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField} {Fu : ℕ → ZMod b → HField}
    (c0 : 0 < c) (nm : n ≤ m)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (SL : ShorterLists h (m - n) b c d Fu) (bQ : b ∣ Q)
    (undo : ∀ u < b, ∀ i j, i + j = n + u →
      substXY φ Y' i j = ent h.turn.xM i j)
    (chain : IntegerOffsetGrowth (selectedStableProfile Y' φ m n Q G) (m - n) d b b) :
    OffsetGrowth Fu (m - n) d b := by
  have Q0 : 0 < Q := by exact_mod_cast T.p_pos
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ Q0
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  have mQ : Q ∣ m := by exact_mod_cast T.p_dvd_N
  have mb : (b : ℤ) ∣ (m : ℤ) := by exact_mod_cast bQ.trans mQ
  have read : ∀ D, D ∣ b → ∀ u, 0 < u → u < D → ∀ i : ℤ,
      (u = m - n → ¬(D : ℤ) ∣ i) →
      Fu u (i : ZMod b) = selectedStableProfile Y' φ m n Q G u ((m : ℤ) - i) := by
    intro D Db u u0 uD i off
    rw [selectedStableProfile, ite_eq_right (by omega : u ≠ 0)]
    exact reduced_selected_positive_profile_read c0 nm T SL bQ Db undo u u0 uD i off
  exact (integer_growth_to_selected_profile SL.dvd mb read chain).2

/-- The actual changed-list selection exports its own reduced square. On the
branch `b<Q`, its very same profile becomes raw and retains its own growth chain. -/
theorem reduced_raw_shorter_from_selected_fields_with_caseA {F B : Diagram} {m c n Q t q₀ d : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField}
    (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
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
    (step : m - n + 2 * c + 3 ≤ d)
    (blank : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
      StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ∃ Ψ : PowerSeries HField,
        PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
        (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
        (∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j) ∧
        (∀ k, 1 ≤ k → k ≤ b → coeff k Ψ = if k = 1 then 1 else 0) ∧
        (∀ u < b, ∀ i j, i + j = n + u → substXY φ Y' i j = ent h.turn.xM i j) ∧
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) := by
  obtain ⟨b, Fu, bQ, chain, projected, cap, width, step', db, span, reach, lists, reflect, leadPeriod,
    leadLeast, leadBlank, lowerBlank⟩ :=
      noDrop_shorter_fields_with_chain_and_cap pair data c0 nm ch h0 h1 T step blank
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  have b_le : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have raw_of_undo
      (undo : ∀ u < b, ∀ i j, i + j = n + u → substXY φ Y' i j = ent h.turn.xM i j) :
      ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b := by
    have SL : ShorterLists h (m - n) b c d Fu := by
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
        rw [← undo u ub i _ total]
        exact lists u ub i i0 fit1 fit2 exc iN
    have intChain : IntegerOffsetGrowth (selectedStableProfile Y' φ m n Q G) (m - n) d b b :=
      stable_period_chain_to_integer (chain rfl)
    exact ⟨SL, reduced_selected_integer_growth_to_offset c0 nm T SL bQ undo intChain⟩
  refine ⟨b, Fu, bQ, chain rfl, projected rfl, ?_, ?_⟩
  · intro small
    have sq : ∀ (u : ℕ) (i : ℤ), 0 < u → u < b → (Q : ℤ) ≤ i →
        i + u ≤ (m : ℤ) - Q → boxX X' m φ u i = 0 :=
      fun u i u0 ub _ _ => cap small u u0 ub i
    obtain ⟨Ψ, Ψ0, Ψ1, compX, compY, trivial, undo⟩ :=
      reduced_common_gauge_fitted_undo FM OB pair (by omega) nm lose data interior ch low h0 h1
        gcd norm b0 b_le sq
    exact ⟨Ψ, Ψ0, Ψ1, compX, compY, trivial, undo, raw_of_undo undo⟩
  · intro empty
    obtain ⟨Ψ, Ψ0, Ψ1, compX, compY, trivial, undo⟩ :=
      caseA_common_gauge_fitted_undo FM OB pair (by omega) nm lose data interior ch low h0 h1
        gcd norm empty
    exact raw_of_undo (fun u ub i j hij => undo u (by omega) i j hij)

/-- The original reduced-only contract is a projection of the same selection. -/
theorem reduced_raw_shorter_from_selected_fields {F B : Diagram} {m c n Q t q₀ d : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField}
    (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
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
    (step : m - n + 2 * c + 3 ≤ d)
    (blank : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
      StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ∃ Ψ : PowerSeries HField,
        PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
        (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
        (∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j) ∧
        (∀ k, 1 ≤ k → k ≤ b → coeff k Ψ = if k = 1 then 1 else 0) ∧
        (∀ u < b, ∀ i j, i + j = n + u → substXY φ Y' i j = ent h.turn.xM i j) ∧
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) := by
  obtain ⟨b, Fu, bQ, chain, projected, reduced, _⟩ :=
    reduced_raw_shorter_from_selected_fields_with_caseA FM OB pair c0 nm lose data interior ch low
      h0 h1 gcd norm T step blank
  exact ⟨b, Fu, bQ, chain, projected, reduced⟩

/-- A proper projected divisor forces the same certified selected pitch to be proper. -/
theorem projected_proper_forces_reduced_pitch {X' : ℕ → ℕ → HField}
    {φ : PowerSeries HField} {m Q b E : ℕ} (Q0 : 0 < Q)
    (gen : AddSubgroup.closure
      (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
        AddSubgroup.zmultiples (E : ℤ))
    (bE : b ∣ E) (small : E < Q) : b < Q := by
  have member : (Q : ℤ) ∈ AddSubgroup.zmultiples (E : ℤ) := by
    rw [← gen]
    exact AddSubgroup.subset_closure (Set.mem_insert _ _)
  have EQ : E ∣ Q := by
    have := Int.mem_zmultiples_iff.mp member
    exact_mod_cast this
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos EQ Q0) bE) small

/-- The original box selection supplies the same raw reduced profile and growth
whenever the actually selected stable pitch is smaller than Q. -/
theorem selected_reduced_raw_shorter_with_inputs_and_carrier {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (∃ C : Carrier HField d, C.m = m ∧ C.H = m - n ∧ C.c = c ∧
        C.X = X' ∧ C.Y = Y' ∧ ∀ i : ℤ, G i = C.g i) ∧
      b ∣ Q ∧ StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ∃ Ψ : PowerSeries HField,
        PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
        (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
        (∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j) ∧
        (∀ k, 1 ≤ k → k ≤ b → coeff k Ψ = if k = 1 then 1 else 0) ∧
        (∀ u < b, ∀ i j, i + j = n + u → substXY φ Y' i j = ent h.turn.xM i j) ∧
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) := by
  obtain ⟨X', Y', φ, p, d, G, ch, low, h0, h1, hp, norm, step, blank, carrier, lists⟩ :=
    exists_boxLists_with_carrier_fields pair h data (by omega) nm interior
  have pQ : p = Q := by
    have e := hp.symm.trans gcd
    have h₁ : (p : ℤ) ∈ AddSubgroup.zmultiples (Q : ℤ) := e ▸ AddSubgroup.mem_zmultiples _
    have h₂ : (Q : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := e.symm ▸ AddSubgroup.mem_zmultiples _
    rw [Int.mem_zmultiples_iff] at h₁ h₂
    exact Nat.dvd_antisymm (by exact_mod_cast h₂) (by exact_mod_cast h₁)
  subst p
  have rows := noDropRows (m + c) FM OB F B pair h m n Q t q₀ (by omega) nm lose data
    interior X' Y' φ ch low h0 h1 gcd norm
  have TL := lists (fun _ => rows)
  have step' : m - n + 2 * c + 3 ≤ d := by
    simpa only [Nat.add_sub_cancel_left] using step
  have blank' : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0 := by
    simpa only [Nat.add_sub_cancel_left] using blank
  obtain ⟨b, Fu, bQ, chain, projected, reduced, full⟩ :=
    reduced_raw_shorter_from_selected_fields_with_caseA FM OB pair c0 nm lose data interior ch low
      h0 h1 gcd norm TL step' blank'
  have carrier' : ∃ C : Carrier HField d, C.m = m ∧ C.H = m - n ∧ C.c = c ∧
      C.X = X' ∧ C.Y = Y' ∧ ∀ i : ℤ, G i = C.g i := by
    simpa only [Nat.add_sub_cancel_left] using carrier
  exact ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, carrier', bQ, chain,
    projected, reduced, full⟩

/-- The previous selected-input API is the projection of the same boxed witness. -/
theorem selected_reduced_raw_shorter_with_inputs {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      b ∣ Q ∧ StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ∃ Ψ : PowerSeries HField,
        PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
        (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
        (∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j) ∧
        (∀ k, 1 ≤ k → k ≤ b → coeff k Ψ = if k = 1 then 1 else 0) ∧
        (∀ u < b, ∀ i j, i + j = n + u → substXY φ Y' i j = ent h.turn.xM i j) ∧
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, _, bQ, chain, projected,
    reduced, _⟩ :=
    selected_reduced_raw_shorter_with_inputs_and_carrier FM OB pair c0 nm lose data interior gcd
  exact ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, bQ, chain, projected, reduced⟩

/-- The original raw-list conclusion, projected from the same selected inputs. -/
theorem selected_reduced_raw_shorter_with_growth {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      b ∣ Q ∧ StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % Q)) (m - n : ℕ) d b ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ∃ Ψ : PowerSeries HField,
        PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
        (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
        (∀ i j, substXY φ Y' i j = substXY Ψ (ent h.turn.xM) i j) ∧
        (∀ k, 1 ≤ k → k ≤ b → coeff k Ψ = if k = 1 then 1 else 0) ∧
        (∀ u < b, ∀ i j, i + j = n + u → substXY φ Y' i j = ent h.turn.xM i j) ∧
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, bQ, chain, projected, reduced⟩ :=
    selected_reduced_raw_shorter_with_inputs FM OB pair c0 nm lose data interior gcd
  exact ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, chain, projected, reduced⟩

end SkewExistenceAyb.OneShort
