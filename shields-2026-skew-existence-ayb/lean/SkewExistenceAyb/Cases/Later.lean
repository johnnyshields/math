/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Consequences
import SkewExistenceAyb.Algebra.LowestStatement
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# The later case with `q₀ ≤ D_X`

`sec:consequences`, "both totals shorter, `m < n`", in the range of the gridded alternative of
`prop:two-boxes`.  `laterGridded_of` splits `LaterGriddedStatement` as the paper does: the
proposition, then the cases of the period `P`, the offset `H = n - m` and the remainder
`e = N - n`.  The data of `lem:lowest` that the statements refer to are built from the entry
(`exists_leadingData`).
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Function

variable {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}

/-- The data of `lem:lowest` on an entry: `p` generates the support of the first diagonal of `X`,
and `W` is the leading profile of the second diagonal, of least period `l`. -/
structure LeadingData (h : Coequal F B N) (m n p l : ℕ) (W : ℤ → HField) : Prop where
  gen : AddSubgroup.closure (support (intList (diagList (ent h.xM) m))) =
    AddSubgroup.zmultiples (p : ℤ)
  p_pos : 0 < p
  ne : W ≠ 0
  periodic : Periodic W p
  l_pos : 0 < l
  least_periodic : Periodic W l
  least : ∀ d : ℤ, Periodic W d → (l : ℤ) ∣ d
  l_dvd : l ∣ p
  p_dvd : p ∣ m
  odd : ∀ i, W (n - i) = -W i
  free : ¬p ∣ n → ∀ i : ℤ, 0 < i → i < n → intList (diagList (ent h.turn.xM) n) i = W i
  grid : p ∣ n → W 0 = 0 ∧
    ∀ i : ℤ, 0 < i → i < n → ¬(p : ℤ) ∣ i → intList (diagList (ent h.turn.xM) n) i = W i
  /-- At `n < m` the profile is blank on `[n, m]`. -/
  short : n < m → ∀ i : ℤ, (n : ℤ) ≤ i → i ≤ m → W i = 0
  /-- `eq:extra-blank`. -/
  extra : ∀ j : ℤ, 0 < j → W (max (m : ℤ) n + j) ≠ 0 → (N : ℤ) - max (m : ℤ) n < j

/-- **`lem:lowest` at an entry** of `sec:consequences`. -/
theorem exists_leadingData (data : Entry h m n Q t D q₀) :
    ∃ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W ∧ p ∣ Q ∧ 2 * Q + p ≤ m ∧
      q₀ ∣ l ∧ t < l := by
  set a := intList (diagList (ent h.xM) m) with ha
  set b := intList (diagList (ent h.turn.xM) n) with hb
  have natCast : ∀ (f : ℕ → HField) (i : ℕ), intList f i = f i := fun f i => by
    rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
  have ne_nat : ∀ (f : ℕ → HField) (x : ℤ), intList f x ≠ 0 → ∃ k : ℕ, (k : ℤ) = x ∧ f k ≠ 0 := by
    intro f x hx
    unfold intList at hx
    split_ifs at hx with h0
    · exact ⟨x.toNat, by omega, hx⟩
    · exact absurd rfl hx
  obtain ⟨skA, skB, hE⟩ := h.lowest_data data.mN data.nN data.vX data.vY
  rw [← ha] at skA hE
  rw [← hb] at skB hE
  have Qm : Q ≤ m := by have := data.double; omega
  have tn : t ≤ n := by
    by_contra c
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have aQ : a (Q : ℤ) ≠ 0 := by
    rw [ha, natCast, diagList, ite_eq_left Qm]
    exact data.activeX
  have bt : b (t : ℤ) ≠ 0 := by
    rw [hb, natCast, diagList, ite_eq_left tn]
    exact data.activeY
  have amin : ∀ x, a x ≠ 0 → (Q : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := ne_nat _ x hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minX k c, rfl]
  have bmin : ∀ x, b x ≠ 0 → (t : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := ne_nat _ x hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minY k c, rfl]
  obtain ⟨p₀, hp₀⟩ := Int.subgroup_cyclic (AddSubgroup.closure (support a))
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hp₀
  have p0 : (0 : ℤ) < p₀.natAbs := by
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
    have mem : (Q : ℤ) ∈ AddSubgroup.zmultiples (p₀.natAbs : ℤ) :=
      hp₀ ▸ AddSubgroup.subset_closure aQ
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 mem
    have := skA.pos _ aQ
    rw [c, Nat.cast_zero, zero_mul] at hz
    omega
  have q0 : (0 : ℤ) < q₀ := by
    have mem : (t : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) :=
      data.gcdY ▸ AddSubgroup.subset_closure bt
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 mem
    have := skB.pos _ bt
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
    rw [c, Nat.cast_zero, zero_mul] at hz
    omega
  obtain ⟨W, l, Wne, Wp, l0, Wl, lmin, q0l, lp, pq, -, tl, pm, q2, Wodd, free, grid, short,
      extra, -⟩ :=
    lowest_profile skA skB (by exact_mod_cast hE) (by exact_mod_cast data.mN)
      (by exact_mod_cast data.nN) p0 q0 hp₀ data.gcdY aQ amin bt bmin
      (by exact_mod_cast data.order)
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, (d : ℤ) = l := ⟨l.toNat, Int.toNat_of_nonneg l0.le⟩
  refine ⟨p₀.natAbs, d, W,
    { gen := hp₀
      p_pos := by exact_mod_cast p0
      ne := Wne
      periodic := Wp
      l_pos := by exact_mod_cast l0
      least_periodic := Wl
      least := lmin
      l_dvd := by exact_mod_cast lp
      p_dvd := by exact_mod_cast pm
      odd := Wodd
      short := fun c => (short (by exact_mod_cast c)).1
      extra := fun j j0 ne => extra j j0 ne
      free := fun c => free (by exact_mod_cast c)
      grid := fun c => ⟨(grid (by exact_mod_cast c)).2.1, (grid (by exact_mod_cast c)).2.2.1⟩ },
    by exact_mod_cast pq, by exact_mod_cast q2, by exact_mod_cast q0l, by exact_mod_cast tl⟩

/-- A common change of variable after which both indices of `X'` are multiples of `P` through
total `N`, with `q₀ ∣ P ∣ l`, `P ∣ D_X`, and the lag `v` of the second reading below `P`. -/
structure Gridded (h : Coequal F B N) (m n l D q₀ P : ℕ) (φ : PowerSeries HField) : Prop where
  P_dvd : P ∣ l
  q₀_dvd : q₀ ∣ P
  dvd_lag : P ∣ D
  lagY : ∃ v < P, (∀ i < v, ∀ j ≤ N, ent h.turn.xM i j = 0) ∧
    ∃ j, v + j ≤ N ∧ ent h.turn.xM v j ≠ 0
  zero : PowerSeries.constantCoeff φ = 0
  one : PowerSeries.coeff 1 φ = 1
  grid : ∀ i j, i + j ≤ N → substXY φ (ent h.xM) i j ≠ 0 → P ∣ i ∧ P ∣ j
  reduced : P < l → P ∣ n - m

/-- The centered profile of `prop:two-boxes` at a reduced period `P`: of least period `P`, odd,
blank on `[-e, e]` with `e = N - n`, and equal to the true leading list off the grid. -/
def CentredProfile (h : Coequal F B N) (n P : ℕ) : Prop :=
  ∃ C : ZMod P → HField, C ≠ 0 ∧ (∀ s, Periodic C s → s = 0) ∧ (∀ y, C (-y) = -C y) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ N - n → C (-i) = 0 ∧ C i = 0) ∧
    ∀ j, 0 < j → j < n → ¬P ∣ j → diagList (ent h.turn.xM) n j = C (j : ZMod P)

/-- **`prop:two-boxes`**, for the entry of `sec:consequences` with `m < n`.  The clause of the
paper on the centered profile at a reduced period is not included.  Not proved here. -/
def TwoBoxesStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < n → n ≤ N → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W →
        D < q₀ ∨ ∃ (P : ℕ) (φ : PowerSeries HField), Gridded h m n l D q₀ P φ

/-- `prop:two-boxes` with the clause on the centered profile (proved in `Boxes/`). -/
def TwoBoxesProfileStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < n → n ≤ N → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W →
        D < q₀ ∨ ∃ (P : ℕ) (φ : PowerSeries HField), Gridded h m n l D q₀ P φ ∧
          (P < l → CentredProfile h n P)

/-- For `m < n` the remainder `e = N - n` is below the least period of the leading profile. -/
theorem LeadingData.remainder_lt {p l : ℕ} {W : ℤ → HField} (L : LeadingData h m n p l W)
    (mn : m < n) (nN : n ≤ N) : N - n < l := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp L.ne
  have l0 : (0 : ℤ) < l := by exact_mod_cast L.l_pos
  set j : ℤ := (x - n - 1) % l + 1 with hj
  have r0 := Int.emod_nonneg (x - n - 1) l0.ne'
  have r1 := Int.emod_lt_of_pos (x - n - 1) l0
  have val : W (n + j) = W x := by
    have := L.least_periodic.int_mul (-((x - n - 1) / l)) x
    rw [← this]
    congr 1
    have := Int.emod_add_ediv_mul (x - n - 1) l
    rw [hj, Int.cast_id]
    linear_combination this
  have e : max (m : ℤ) n = n := max_eq_right (by exact_mod_cast mn.le)
  have := L.extra j (by omega) (by rw [e, val]; exact hx)
  rw [e] at this
  omega

/-- A centered profile blank on `[-e, e]` has period at least `2 e + 3`. -/
theorem CentredProfile.width {P : ℕ} (hP : 0 < P) (c : CentredProfile h n P) :
    2 * (N - n) + 3 ≤ P := by
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨C, ne, -, odd, blank, -⟩ := c
  obtain ⟨y, hy⟩ := Function.ne_iff.mp ne
  have zero : C 0 = 0 := by
    have h0 := odd 0
    rw [neg_zero] at h0
    have : (2 : HField) * C 0 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have pos : ∀ z : ZMod P, C z ≠ 0 → N - n < z.val ∧ z.val + (N - n) < P := by
    intro z hz
    have lt := z.val_lt
    have cz : ((z.val : ℕ) : ZMod P) = z := ZMod.natCast_zmod_val z
    refine ⟨?_, ?_⟩
    · by_contra c'
      rcases Nat.eq_zero_or_pos z.val with v0 | v0
      · rw [← cz, v0, Nat.cast_zero] at hz
        exact hz zero
      · exact hz (cz ▸ (blank z.val v0 (by omega)).2)
    · by_contra c'
      have b := (blank (P - z.val) (by omega) (by omega)).1
      rw [Nat.cast_sub lt.le, ZMod.natCast_self, zero_sub, neg_neg, cz] at b
      exact hz b
  have ny : C (-y) ≠ 0 := by
    rw [odd]
    exact neg_ne_zero.mpr hy
  have a := pos y hy
  have b := pos (-y) ny
  have y0 : y ≠ 0 := fun e => hy (e ▸ zero)
  have : NeZero y := ⟨y0⟩
  rw [ZMod.val_neg_of_ne_zero] at b
  have ne' : y.val ≠ P - y.val := by
    intro e
    have : -y = y := by
      apply ZMod.val_injective
      rw [ZMod.val_neg_of_ne_zero]
      omega
    have h1 := odd y
    rw [this] at h1
    have two : (2 : HField) * C y = 0 := by linear_combination h1
    exact hy ((mul_eq_zero.mp two).resolve_left two_ne_zero)
  omega

/-- The later case on a grid, restricted by the condition `C` on `(N, m, n, p, l, P)`. -/
def GridCase (C : (N m n p l P : ℕ) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → q₀ ≤ D → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W → N - n < l →
      ∀ (P : ℕ) (φ : PowerSeries HField), Gridded h m n l D q₀ P φ → C N m n p l P →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- A change off the period `l` below the total `n` of the normalized matrix. -/
def ChangeBelow (h : Coequal F B N) (n l : ℕ) (φ : PowerSeries HField) : Prop :=
  ∃ i j, i + j < n ∧ substXY φ (ent h.xM) i j ≠ 0 ∧ ¬(l ∣ i ∧ l ∣ j)

/-- A reduced grid, `P < l`, with its centered profile, in the branch `C` on the place of the
first change off `l` of `substXY φ`.  `φ` is not normalized here; `Boxes.reduced_of` derives the
statement from the physical statements on the normalized matrix. -/
def ReducedCase (C : Prop → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → q₀ ≤ D → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W →
      ∀ (P : ℕ) (φ : PowerSeries HField), Gridded h m n l D q₀ P φ → P < l →
        CentredProfile h n P → 2 * (N - n) + 3 ≤ P → C (ChangeBelow h n l φ) →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- `subsec:lower-choice`: the first change off `l` is strictly below `n`.  Follows from
`Boxes.early_endpoint_of`. -/
def EarlyChangeStatement : Prop := ReducedCase fun c => c

/-- `subsec:at-projection`: no change off `l` below `n`.  Follows from
`Boxes.early_endpoint_of`. -/
def EndpointChangeStatement : Prop := ReducedCase fun c => ¬c

/-- `P = l` and `p ≤ H`: `subsec:unreduced-lower` with its continuations,
`subsec:displaced-placements`.  Not proved here. -/
def AlignedGridStatement : Prop := GridCase fun _ m n p l P => P = l ∧ p ≤ n - m

/-- `P = l` and `H < p ≤ H + e`: the overhang.  Not proved here. -/
def OverhangGridStatement : Prop :=
  GridCase fun N m n p l P => P = l ∧ n - m < p ∧ p ≤ N - m

/-- `P = l` and `H + e < p`: `prop:short-history`, `subsec:displaced-placements`.  Not proved
here. -/
def ShortHistoryGridStatement : Prop := GridCase fun N m _ p l P => P = l ∧ N - m < p

/-- **`LaterGriddedStatement`** from `prop:two-boxes`, the two places of the first change at a
reduced period and the three ranges
at `P = l`. -/
theorem laterGridded_of (h2 : TwoBoxesProfileStatement) (he : EarlyChangeStatement)
    (hf : EndpointChangeStatement)
    (ha : AlignedGridStatement) (ho : OverhangGridStatement) (hs : ShortHistoryGridStatement) :
    LaterGriddedStatement := by
  intro N FM EB F B pair h m n Q t D q₀ hc lose data
  obtain ⟨nN, mn, qD⟩ := hc
  obtain ⟨p, l, W, L, -⟩ := exists_leadingData data
  rcases h2 N FM EB F B pair h m n Q t D q₀ mn data.nN lose data p l W L with c | ⟨P, φ, G, prof⟩
  · omega
  have run : ∀ C : (N m n p l P : ℕ) → Prop, GridCase C → C N m n p l P →
      ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B) := fun C k c =>
    k N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W L (L.remainder_lt mn data.nN)
      P φ G c
  have Pl : P ≤ l := Nat.le_of_dvd L.l_pos G.P_dvd
  rcases lt_or_eq_of_le Pl with c | c
  · have P0 : 0 < P := Nat.pos_of_dvd_of_pos G.P_dvd L.l_pos
    have w := (prof c).width P0
    by_cases ch : ChangeBelow h n l φ
    · exact he N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W L P φ G c (prof c) w ch
    · exact hf N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W L P φ G c (prof c) w ch
  rcases le_or_gt p (n - m) with c' | c'
  · exact run _ ha ⟨c, c'⟩
  rcases le_or_gt p (N - m) with c'' | c''
  · exact run _ ho ⟨c, c', c''⟩
  · exact run _ hs ⟨c, c''⟩

/-- At a full opposite total the lag of the second reading is its support minimum, `v_Y = t`
(`eq:pivot`). -/
theorem lagY_of_full_opposite (pair : IsNonrotationPair F B) (data : Entry h m N Q t D q₀) :
    (∀ i < t, ∀ j ≤ N, ent h.turn.xM i j = 0) ∧ ∃ j, t + j ≤ N ∧ ent h.turn.xM t j ≠ 0 := by
  have tQ := data.order
  have tN : t ≤ N := by have := data.double; have := data.mN; omega
  have ne : ¬ IsTranslate F (rotate B) := (isNonrotationPair_rotate_right pair).not_same
  obtain ⟨v, -, -, -, -, rows, j, vj, vne⟩ := h.turn.exists_pivot_row cutWindow ne
  have le : v ≤ t := by
    by_contra c
    exact data.activeY (rows t (by omega) (N - t) (Nat.sub_le _ _))
  have ge : t ≤ v := by
    have tot : v + j = N := by
      by_contra c
      exact vne (data.vY v j (by omega) (by omega) (by omega))
    by_contra c
    refine vne ?_
    rw [show j = N - v by omega]
    exact data.minY v (by omega)
  have e : v = t := by omega
  subst e
  exact ⟨rows, j, vj, vne⟩

end SkewExistenceAyb.Induction
