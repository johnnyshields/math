/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Cited
import SkewExistenceAyb.Induction.Orientation
import SkewExistenceAyb.Boundary.Pivot
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Algebra.LowestBridge
import SkewExistenceAyb.Top.TwoLoss
import SkewExistenceAyb.Classification.Necessity

/-!
# `sec:consequences`: the strong induction for `thm:oriented` and `thm:first-mark`

The induction on the span is proved.  A nonrotation pair with at most two losses in one of the
two readings is `lem:losses`.  Otherwise both readings have a first nonzero diagonal, the two
support minima differ (`lem:lowest`), and the reading with the larger minimum is taken first.
The cases of `sec:consequences` on the totals `m`, `n` of the two first diagonals, on the lag `D`
and on the support divisor `q₀` of the second are the named statements below.  Each asks for one
proper chart on one member of the pair; `lem:orientation` and `lem:maximal` do the rest.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Function Finset

/-- Both readings of the mate have more than two losses: `lem:losses` does not apply. -/
def TwoReadingsLose (F B : Diagram) : Prop :=
  2 < (losses F B).card ∧ 2 < (losses F (rotate B)).card

/-- The entry of the case analysis: the two first nonzero diagonals, of totals `m`, `n`, with
support minima `t < Q`, the lag `D` of the first reading and the gcd `q₀` of the support of the
second diagonal. -/
structure Entry {F B : Diagram} {N : ℕ} (h : Coequal F B N) (m n Q t D q₀ : ℕ) : Prop where
  /-- No entry of `X` of total below `m`. -/
  vX : VanishesBelow (ent h.xM) N m
  /-- No entry of `Y` of total below `n`. -/
  vY : VanishesBelow (ent h.turn.xM) N n
  /-- `Q` is active. -/
  activeX : ent h.xM Q (m - Q) ≠ 0
  /-- `Q` is least. -/
  minX : ∀ i < Q, ent h.xM i (m - i) = 0
  /-- `t` is active. -/
  activeY : ent h.turn.xM t (n - t) ≠ 0
  /-- `t` is least. -/
  minY : ∀ i < t, ent h.turn.xM i (n - i) = 0
  /-- `q₀` generates the subgroup of the support of the second diagonal. -/
  gcdY : AddSubgroup.closure (support (intList (diagList (ent h.turn.xM) n))) =
    AddSubgroup.zmultiples (q₀ : ℤ)
  /-- `lem:lowest`: the support minima are ordered. -/
  order : t < Q
  /-- The lag of the first reading is positive. -/
  lag_pos : 0 < D
  /-- The inputs agree below the lag. -/
  lag_eq : ∀ i < D, uA h.left i = uA h.right i
  /-- The inputs differ at the lag. -/
  lag_ne : uA h.left D ≠ uA h.right D
  /-- `eq:pivot`. -/
  lag_le : D ≤ Q
  /-- `eq:pivot`. -/
  double : 2 * Q + 1 ≤ m
  /-- The first total is at most the span. -/
  mN : m ≤ N
  /-- The second total is at most the span. -/
  nN : n ≤ N

/-- One case of `sec:consequences`: under `F_{<N}` and `E_{<N}`, a nonrotation pair of span `N`
with more than two losses in both readings, whose entry data satisfy `C`, has a proper chart on
one of its two members. -/
def CaseStatement (C : (N m n Q D q₀ : ℕ) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      C N m n Q D q₀ → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- `sec:consequences`, "a full first total", `n = N` (`sec:top`, `subsec:empty-colors`,
`subsec:reverse-masks`). -/
def FullBothStatement : Prop := CaseStatement fun N m n _ _ _ => m = N ∧ n = N

/-- `sec:consequences`, "a full first total", `n < N`: the shifted test of `sec:top`. -/
def FullShortStatement : Prop := CaseStatement fun N m n _ _ _ => m = N ∧ n < N

/-- `sec:consequences`, "the other full total", `m < N = n` (`sec:departures`,
`sec:one-short`, `sec:last-column`; uses `lem:short-return`, `lem:two-cuts`, `lem:short-slab`,
`prop:upper-chain`, `prop:short-history`, `lem:stopped-power`, `lem:force-stop`). -/
def FullOppositeStatement : Prop := CaseStatement fun N m n _ _ _ => m < N ∧ n = N

/-- `sec:consequences`, "both totals shorter, `m ≥ n`", the first alternative of
`lem:whole-layer`, `D_X = Q` (`subsec:no-drop`). -/
def ShorterNoDropStatement : Prop := CaseStatement fun N m n Q D _ => m < N ∧ n ≤ m ∧ D = Q

/-- `sec:consequences`, "both totals shorter, `m ≥ n`", `D_X < Q` (`lem:whole-layer`,
`subsec:alternating`, `sec:higher`, `sec:shifted`, `sec:changes`, `sec:clocks`, `sec:centers`,
`sec:cells`, `sec:terminal-cases`; uses `lem:older-reach`, `lem:cap-input`). -/
def ShorterDropStatement : Prop := CaseStatement fun N m n Q D _ => m < N ∧ n ≤ m ∧ D < Q

/-- `sec:consequences`, "both totals shorter, `m < n`", the range of the gridded alternative of
`prop:two-boxes`, `q₀ ≤ D_X` (`subsec:lower-choice`, `subsec:at-projection`,
`subsec:unreduced-lower`, `subsec:displaced-placements`, `prop:short-history`). -/
def LaterGriddedStatement : Prop :=
  CaseStatement fun N m n _ D q₀ => n < N ∧ m < n ∧ q₀ ≤ D

/-- `sec:consequences`, "both totals shorter, `m < n`", `D_X < q₀` (`subsec:small-lag-order`
and after; uses `lem:late-extension`, `lem:short-return`, `lem:original-stop`, `sec:clocks`,
`sec:cells`). -/
def LaterSmallLagStatement : Prop :=
  CaseStatement fun N m n _ D q₀ => n < N ∧ m < n ∧ D < q₀

/-- No case asks for more than the theorem: each follows from `thm:first-mark`.  Given the cited
statements the seven cases are therefore together equivalent to it. -/
theorem caseStatement_of_firstMark (h : FirstMarkStatement) (C : (N m n Q D q₀ : ℕ) → Prop) :
    CaseStatement C := by
  intro N _ _ F B pair _ _ _ _ _ _ _ _ _ _
  obtain ⟨χ, hχ, hc⟩ := firstMarkStatement_iff.mp h (span F) F B pair rfl
  exact ⟨χ, hχ, Or.inl hc⟩

private theorem xM_congr {F G₁ G₂ : Diagram} {N : ℕ} (e : G₁ = G₂) (h₁ : Coequal F G₁ N)
    (h₂ : Coequal F G₂ N) : h₁.xM = h₂.xM := by
  subst e
  rfl

/-- The entry data of one reading, before the two readings are ordered. -/
private theorem reading_data {F G : Diagram} {N : ℕ} (h : Coequal F G N)
    (hne : ¬ IsTranslate F G) :
    ∃ m Q D, VanishesBelow (ent h.xM) N m ∧ ent h.xM Q (m - Q) ≠ 0 ∧
      (∀ i < Q, ent h.xM i (m - i) = 0) ∧ 0 < D ∧ (∀ i < D, uA h.left i = uA h.right i) ∧
      uA h.left D ≠ uA h.right D ∧ D ≤ Q ∧ 2 * Q + 1 ≤ m ∧ m ≤ N := by
  obtain ⟨D, m, Q, D0, hu, hune, hvan, -, hQne, hQmin, hDQ, hQ2, hmN, -⟩ :=
    h.pivot cutWindow hne
  exact ⟨m, Q, D, hvan, hQne, hQmin, D0, hu, hune, hDQ, hQ2, hmN⟩

/-- **`lem:lowest` at the entry**: one of the two readings of the mate carries the larger support
minimum. -/
theorem exists_entry {F G : Diagram} {N : ℕ} (hn : IsNonrotationPair F G) (hN : span F = N) :
    ∃ (B : Diagram) (h : Coequal F B N) (m n Q t D q₀ : ℕ), (B = G ∨ B = rotate G) ∧
      Entry h m n Q t D q₀ := by
  have h : Coequal F G N := ⟨hn.left, hn.right, hn.coequal, hN⟩
  have hn' := isNonrotationPair_rotate_right hn
  obtain ⟨m, Q, D, vX, aX, mX, D0, lq, ln, DQ, Q2, mN⟩ := reading_data h hn.not_same
  obtain ⟨n, t, D', vY, aY, mY, D0', lq', ln', DQ', Q2', nN⟩ := reading_data h.turn hn'.not_same
  have gcd : ∀ (f : ℕ → HField), ∃ q₀ : ℕ,
      AddSubgroup.closure (support (intList f)) = AddSubgroup.zmultiples (q₀ : ℤ) := by
    intro f
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic (AddSubgroup.closure (support (intList f)))
    refine ⟨d.natAbs, ?_⟩
    rw [hd, ← AddSubgroup.zmultiples_eq_closure, Int.zmultiples_natAbs]
  have Qm : Q ≤ m := by omega
  have tn : t ≤ n := by omega
  -- the two minima differ
  have ne : Q ≠ t := by
    obtain ⟨skA, skB, hE⟩ := h.lowest_data mN nN vX vY
    have hnat : ∀ (f : ℕ → HField) (i : ℤ), intList f i ≠ 0 →
        ∃ k : ℕ, (k : ℤ) = i ∧ f k ≠ 0 := fun f i hi => by
      unfold intList at hi
      split_ifs at hi with h0
      · exact ⟨i.toNat, by omega, hi⟩
      · exact absurd rfl hi
    have hcast : ∀ (f : ℕ → HField) (i : ℕ), intList f i = f i := fun f i => by
      rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
    have least : ∀ (X : ℕ → ℕ → HField) (m Q : ℕ), (∀ i < Q, X i (m - i) = 0) →
        ∀ x : ℤ, intList (diagList X m) x ≠ 0 → (Q : ℤ) ≤ x := by
      intro X m Q hmin x hx
      obtain ⟨k, rfl, hk⟩ := hnat _ x hx
      refine Int.ofNat_le.mpr (not_lt.1 fun c => hk ?_)
      unfold diagList
      split_ifs
      exacts [hmin k c, rfl]
    have at_ : ∀ (X : ℕ → ℕ → HField) (m Q : ℕ), Q ≤ m → X Q (m - Q) ≠ 0 →
        intList (diagList X m) (Q : ℤ) ≠ 0 := by
      intro X m Q hQ ha
      rw [hcast, diagList, ite_eq_left hQ]
      exact ha
    have := lowest_minima_ne skA skB (by exact_mod_cast hE) (by exact_mod_cast mN)
      (by exact_mod_cast nN) (at_ _ m Q Qm aX) (least _ m Q mX) (at_ _ n t tn aY)
      (least _ n t mY)
    exact_mod_cast this
  rcases lt_or_gt_of_ne ne with c | c
  · have e : h.turn.turn.xM = h.xM := xM_congr SkewGluing.rotate_rotate _ _
    have eR : uA h.turn.turn.right = uA h.right := by
      have : ∀ (A A' : Diagram) (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A'), A = A' →
          uA hA = uA hA' := fun _ _ _ _ e => by subst e; rfl
      exact this _ _ _ _ SkewGluing.rotate_rotate
    obtain ⟨q₀, hq₀⟩ := gcd (diagList (ent h.xM) m)
    refine ⟨rotate G, h.turn, n, m, t, Q, D', q₀, Or.inr rfl, vY, by rw [e]; exact vX, aY, mY,
      by rw [e]; exact aX, by rw [e]; exact mX, by rw [e]; exact hq₀, c, D0', lq', ln', DQ', Q2',
      nN, mN⟩
  · obtain ⟨q₀, hq₀⟩ := gcd (diagList (ent h.turn.xM) n)
    exact ⟨G, h, m, n, Q, t, D, q₀, Or.inl rfl, vX, vY, aX, mX, aY, mY, hq₀, c, D0, lq, ln, DQ,
      Q2, mN, nN⟩

/-- **The strong induction of `sec:consequences`**: `thm:first-mark` and `thm:oriented` at every
span, from the four cited statements and the seven cases. -/
theorem firstMark_and_oriented (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hFib : PrescribedFiberStatement)
    (c1 : FullBothStatement) (c2 : FullShortStatement) (c3 : FullOppositeStatement)
    (c4 : ShorterNoDropStatement) (c5 : ShorterDropStatement) (c6 : LaterGriddedStatement)
    (c7 : LaterSmallLagStatement) : ∀ N, FirstMarkAt N ∧ OrientedAt N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have FM : FirstMarkBelow N := fun n hn => (ih n hn).1
    have EB : OrientedBelow N := fun n hn => (ih n hn).2
    have hmax := maximalPitch_of_cited hP hfix hfaith hFib N
    have main : OrientedAt N := by
      intro F G hn hN
      by_cases two : (losses F G).card ≤ 2 ∨ (losses F (rotate G)).card ≤ 2
      · refine lossesStatement_of_cited hP hfix hfaith hFib N FM F G hn hN ?_
        rcases two with t | t
        exacts [⟨G, Or.inl rfl, t⟩, ⟨rotate G, Or.inr rfl, t⟩]
      rw [not_or, not_le, not_le] at two
      obtain ⟨B, h, m, n, Q, t, D, q₀, hB, data⟩ := exists_entry hn hN
      have pair : IsNonrotationPair F B := by
        rcases hB with rfl | rfl
        exacts [hn, isNonrotationPair_rotate_right hn]
      have lose : TwoReadingsLose F B := by
        rcases hB with rfl | rfl
        · exact two
        refine ⟨two.2, ?_⟩
        rw [SkewGluing.rotate_rotate]
        exact two.1
      have run : ∀ C : (N m n Q D q₀ : ℕ) → Prop, CaseStatement C → C N m n Q D q₀ →
          ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B) :=
        fun C c hC => c N FM EB F B pair h m n Q t D q₀ hC lose data
      have chart : ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B) := by
        have mN := data.mN
        have nN := data.nN
        have DQ := data.lag_le
        rcases mN.lt_or_eq with hm | hm
        swap
        · rcases nN.lt_or_eq with hn' | hn'
          exacts [run _ c2 ⟨hm, hn'⟩, run _ c1 ⟨hm, hn'⟩]
        rcases nN.lt_or_eq with hn' | hn'
        swap
        · exact run _ c3 ⟨hm, hn'⟩
        by_cases mn : n ≤ m
        · rcases DQ.lt_or_eq with d | d
          exacts [run _ c5 ⟨hm, mn, d⟩, run _ c4 ⟨hm, mn, d⟩]
        by_cases d : q₀ ≤ D
        · exact run _ c6 ⟨hn', by omega, d⟩
        · exact run _ c7 ⟨hn', by omega, by omega⟩
      have co : OrientedConclusion F B pair.left :=
        orientedConclusion_of_chart hmax FM pair hN chart
      rcases hB with rfl | rfl
      · exact co
      obtain ⟨T, hT, b, hTr, hb, hbN, ht, hlag⟩ := co
      refine ⟨T, hT, b, ?_, hb, hbN, ht, hlag⟩
      rcases hTr with e | e
      · exact Or.inr e
      · exact Or.inl (e.trans SkewGluing.rotate_rotate)
    exact ⟨main.firstMarkAt, main⟩

/-- **`thm:first-mark`** from the cited statements and the seven cases. -/
theorem firstMarkStatement_of_cases (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hFib : PrescribedFiberStatement)
    (c1 : FullBothStatement) (c2 : FullShortStatement) (c3 : FullOppositeStatement)
    (c4 : ShorterNoDropStatement) (c5 : ShorterDropStatement) (c6 : LaterGriddedStatement)
    (c7 : LaterSmallLagStatement) : FirstMarkStatement :=
  firstMarkStatement_iff.mpr fun N =>
    (firstMark_and_oriented hP hfix hfaith hFib c1 c2 c3 c4 c5 c6 c7 N).1

/-- **`thm:connected`(i)** from the cited statements and the seven cases. -/
theorem connectedPresentation_of_cases (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hFib : PrescribedFiberStatement)
    (c1 : FullBothStatement) (c2 : FullShortStatement) (c3 : FullOppositeStatement)
    (c4 : ShorterNoDropStatement) (c5 : ShorterDropStatement) (c6 : LaterGriddedStatement)
    (c7 : LaterSmallLagStatement) : ConnectedPresentationStatement :=
  connectedPresentation_of
    (firstMarkStatement_of_cases hP hfix hfaith hFib c1 c2 c3 c4 c5 c6 c7) hFib

/-- The full-diagonal cases carry an active pair strictly inside `(Q, N - Q)`: otherwise the
reading has at most two losses. -/
theorem exists_interior_of_full {F B : Diagram} {N n Q t D q₀ : ℕ} {h : Coequal F B N}
    (lose : TwoReadingsLose F B) (data : Entry h N n Q t D q₀) :
    ∃ a, Q < a ∧ a < N - Q ∧ diagList (ent h.xM) N a ≠ 0 := by
  by_contra c
  push Not at c
  have hmin : ∀ i < Q, diagList (ent h.xM) N i = 0 := fun i hi => by
    unfold diagList
    split_ifs
    exacts [data.minX i hi, rfl]
  exact absurd (Top.losses_le_two h data.vX hmin c) (not_le.mpr lose.1)

end SkewExistenceAyb.Induction
