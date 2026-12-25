/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Box
import SkewExistenceAyb.Induction.NoDrop
import SkewExistenceAyb.Layers.WholeLayerAnchor
import SkewExistenceAyb.Algebra.LowestStatement
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# `lem:whole-layer` on a coequal pair, and the two cases of shorter totals with `m ≥ n`

The data of `subsec:higher-choice` are built from the entry data of `sec:consequences`
(`exists_carrier_of_entry`).  With `lem:whole-layer` this gives the two alternatives on the
matrices of the pair: at `D = Q` every positive carrier layer through cost `N - m` vanishes
(`wholeLayerNoDrop`), and at `D < Q` the first nonzero layer is a skew periodic slice of period
`k` with `D < k` (`shorterDrop_of_slice`).  In the first alternative and at `p < Q` the lists on
the box of the first total satisfy `TopLists` (`noDropInterior_of_box`).
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Matrix Finset
  SkewExistenceAyb.Layers Function SkewExistenceAyb.Top

/-! ## Common changes of variable as unit lower triangular matrices -/

variable {N : ℕ}

private def UnitLower (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) : Prop :=
  (∀ i j, i < j → Φ i j = 0) ∧ ∀ i, Φ i i = 1

private theorem UnitLower.mul {L M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}
    (hL : UnitLower L) (hM : UnitLower M) : UnitLower (L * M) := by
  constructor
  · intro i j h
    rw [mul_apply]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i k with c | c
    · rw [hL.1 i k c, zero_mul]
    · rw [hM.1 k j (c.trans_lt h), mul_zero]
  · intro i
    rw [mul_apply, sum_eq_single i, hL.2, hM.2, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with c | c
      · rw [hM.1 k i c, mul_zero]
      · rw [hL.1 i k c, zero_mul]
    · exact fun c => absurd (mem_univ _) c

private theorem sum_fin_of_le (f : ℕ → HField) {i : ℕ} (hi : i ≤ N) (h : ∀ p, i < p → f p = 0) :
    ∑ p ∈ range (i + 1), f p = ∑ p : Fin (N + 1), f p.val := by
  rw [Fin.sum_univ_eq_sum_range]
  refine sum_subset (range_mono (by omega)) fun p _ hp => h p ?_
  rw [mem_range] at hp
  omega

private theorem changed_matrix (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField)
    {X Y X' Y' : ℕ → ℕ → HField} (hX : ∀ i j : Fin (N + 1), X i.val j.val = M i j)
    (c : Changed X Y X' Y') :
    ∃ Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField, UnitLower Φ ∧
      ∀ i j : Fin (N + 1), X' i.val j.val = (Φ * M * Φᵀ) i j := by
  induction c with
  | refl =>
    refine ⟨1, ⟨fun i j h => one_apply_ne h.ne, fun i => one_apply_eq i⟩, fun i j => ?_⟩
    rw [transpose_one, Matrix.mul_one, Matrix.one_mul, hX]
  | @step X₁ Y₁ θ r hr _ ih =>
    obtain ⟨Φ, hΦ, e⟩ := ih
    have h0 := constantCoeff_shift θ r
    have h1 := coeff_one_shift θ hr
    set Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
      of fun i p => powC (shift θ r) i.val p.val with hΨ
    have low : UnitLower Ψ :=
      ⟨fun i j h => by rw [hΨ, of_apply, powC_of_lt h0 h],
        fun i => by rw [hΨ, of_apply, powC_self h0 h1]⟩
    refine ⟨Ψ * Φ, low.mul hΦ, fun i j => ?_⟩
    have assoc : Ψ * Φ * M * (Ψ * Φ)ᵀ = Ψ * (Φ * M * Φᵀ) * Ψᵀ := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    have inner : ∀ p : ℕ,
        ∑ q ∈ range (j.val + 1), powC (shift θ r) i.val p * powC (shift θ r) j.val q * X₁ p q
          = ∑ q : Fin (N + 1),
              powC (shift θ r) i.val p * powC (shift θ r) j.val q.val * X₁ p q.val := fun p =>
      sum_fin_of_le (fun q => powC (shift θ r) i.val p * powC (shift θ r) j.val q * X₁ p q)
        (Nat.le_of_lt_succ j.isLt) fun q hq => by rw [powC_of_lt h0 hq, mul_zero, zero_mul]
    rw [assoc, substXY]
    rw [sum_fin_of_le _ (Nat.le_of_lt_succ i.isLt) fun p hp =>
      sum_eq_zero fun q _ => by rw [powC_of_lt h0 hp, zero_mul, zero_mul]]
    simp only [inner]
    rw [mul_apply, sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_apply, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [← e, transpose_apply, hΨ, of_apply, of_apply]
    ring

/-- Rows below `R` that vanish still vanish. -/
private theorem rows_preserved {M Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}
    (hΦ : UnitLower Φ) {R : ℕ} (hR : ∀ i j : Fin (N + 1), i.val < R → M i j = 0)
    (i j : Fin (N + 1)) (hi : i.val < R) : (Φ * M * Φᵀ) i j = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [mul_apply, sum_eq_zero fun k _ => ?_, zero_mul]
  rcases lt_or_ge i k with c | c
  · rw [hΦ.1 i k c, zero_mul]
  · rw [hR k l (lt_of_le_of_lt (show k.val ≤ i.val from c) hi), mul_zero]

/-- The first nonzero entry of the first nonzero row is unchanged. -/
private theorem pivot_preserved {M Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}
    (hΦ : UnitLower Φ) (i j : Fin (N + 1)) (hR : ∀ k l : Fin (N + 1), k < i → M k l = 0)
    (hj : ∀ l < j, M i l = 0) : (Φ * M * Φᵀ) i j = M i j := by
  have row : ∀ l, (Φ * M) i l = M i l := fun l => by
    rw [mul_apply, sum_eq_single i, hΦ.2, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with c | c
      · rw [hR k l c, mul_zero]
      · rw [hΦ.1 i k c, zero_mul]
    · exact fun c => absurd (mem_univ _) c
  rw [mul_apply, sum_eq_single j, row, transpose_apply, hΦ.2, mul_one]
  · intro l _ hl
    rw [row, transpose_apply]
    rcases lt_or_gt_of_ne hl with c | c
    · rw [hj l c, zero_mul]
    · rw [hΦ.1 j l c, mul_zero]
  · exact fun c => absurd (mem_univ _) c

/-- A change of variable keeps the vanishing below a total and the diagonal of that total. -/
private theorem changed_diagonal {X Y X' Y' : ℕ → ℕ → HField} {n : ℕ}
    (hY : ∀ i j, i + j < n → Y i j = 0) (c : Changed X Y X' Y') :
    (∀ i j, i + j < n → Y' i j = 0) ∧ ∀ i j, i + j = n → Y' i j = Y i j := by
  induction c with
  | refl => exact ⟨hY, fun _ _ _ => rfl⟩
  | @step X₁ Y₁ θ r hr _ ih =>
    have h0 := constantCoeff_shift θ r
    have h1 := coeff_one_shift θ hr
    constructor
    · intro i j c'
      refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
      rw [mem_range] at hp hq
      rw [ih.1 p q (by omega), mul_zero]
    · intro i j c'
      rw [← ih.2 i j c', substXY, sum_eq_single i, sum_eq_single j, powC_self h0 h1,
        powC_self h0 h1, one_mul, one_mul]
      · intro q hq ne
        rw [mem_range] at hq
        rw [ih.1 i q (by omega), mul_zero]
      · exact fun c'' => absurd (mem_range.mpr (by omega)) c''
      · intro p hp ne
        rw [mem_range] at hp
        refine sum_eq_zero fun q hq => ?_
        rw [mem_range] at hq
        rw [ih.1 p q (by omega), mul_zero]
      · exact fun c'' => absurd (mem_range.mpr (by omega)) c''

/-- The same changes of variable with the two arrays exchanged. -/
private theorem changed_swap {X Y X' Y' : ℕ → ℕ → HField} (c : Changed X Y X' Y') :
    Changed Y X Y' X' := by
  induction c with
  | refl => exact .refl
  | step θ r hr _ ih => exact .step θ r hr ih

/-! ## The data of `subsec:higher-choice` -/

private theorem intList_natCast (f : ℕ → HField) (i : ℕ) : intList f i = f i := by
  rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]

private theorem intList_ne {f : ℕ → HField} {x : ℤ} (hx : intList f x ≠ 0) :
    ∃ k : ℕ, (k : ℤ) = x ∧ f k ≠ 0 := by
  unfold intList at hx
  split_ifs at hx with h0
  · exact ⟨x.toNat, by omega, hx⟩
  · exact absurd rfl hx

/-- **`subsec:higher-choice`**: the coefficient matrices of a coequal pair with `n ≤ m < N`,
with the first-diagonal data read off `lem:lowest`. -/
private theorem exists_carrier_of_entry {F B : Diagram} {m c n Q t D q₀ : ℕ}
    (h : Coequal F B (m + c)) (data : Entry h m n Q t D q₀) (nm : n ≤ m) :
    ∃ (d : ℕ) (_ : NeZero d) (S : Carrier HField d), S.m = m ∧ S.c = c ∧ S.H = m - n ∧ S.Q = Q ∧
      S.X = ent h.xM ∧ S.Y = ent h.turn.xM ∧ d ∣ Q ∧
      ∃ p : ℕ, d ∣ p ∧ p ∣ Q ∧ p ∣ m ∧ 2 * Q + p ≤ m ∧
        AddSubgroup.closure (support (intList (diagList (ent h.xM) m))) =
          AddSubgroup.zmultiples (p : ℤ) ∧
        ∀ j, 0 < j → j < n → (m - n = 0 → ¬p ∣ j) →
          ent h.turn.xM j (n - j) = S.g ((j + (m - n) : ℕ) : ZMod d) := by
  set a := intList (diagList (ent h.xM) m) with ha
  set b := intList (diagList (ent h.turn.xM) n) with hb
  have mN : m ≤ m + c := by omega
  have nN : n ≤ m + c := by omega
  obtain ⟨skA, skB, hE⟩ := h.lowest_data mN nN data.vX data.vY
  rw [← ha] at skA hE
  rw [← hb] at skB hE
  have Qm : Q ≤ m := by have := data.double; omega
  have tn : t ≤ n := by
    by_contra c'
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have aQ : a (Q : ℤ) ≠ 0 := by
    rw [ha, intList_natCast, diagList, ite_eq_left Qm]
    exact data.activeX
  have bt : b (t : ℤ) ≠ 0 := by
    rw [hb, intList_natCast, diagList, ite_eq_left tn]
    exact data.activeY
  have amin : ∀ x, a x ≠ 0 → (Q : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := intList_ne hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c' => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minX k c', rfl]
  have bmin : ∀ x, b x ≠ 0 → (t : ℤ) ≤ x := by
    intro x hx
    obtain ⟨k, rfl, hk⟩ := intList_ne hx
    refine Int.ofNat_le.mpr (not_lt.1 fun c' => hk ?_)
    unfold diagList
    split_ifs
    exacts [data.minY k c', rfl]
  obtain ⟨p₀, hp₀⟩ := Int.subgroup_cyclic (AddSubgroup.closure (support a))
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hp₀
  have memQ : (Q : ℤ) ∈ AddSubgroup.zmultiples (p₀.natAbs : ℤ) :=
    hp₀ ▸ AddSubgroup.subset_closure aQ
  have p0 : (0 : ℤ) < p₀.natAbs := by
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c' => ?_)
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 memQ
    have := skA.pos _ aQ
    rw [c', Nat.cast_zero, zero_mul] at hz
    omega
  have q0 : (0 : ℤ) < q₀ := by
    have mem : (t : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) :=
      data.gcdY ▸ AddSubgroup.subset_closure bt
    obtain ⟨z, hz⟩ := Int.mem_zmultiples_iff.1 mem
    have := skB.pos _ bt
    refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c' => ?_)
    rw [c', Nat.cast_zero, zero_mul] at hz
    omega
  obtain ⟨Bf, l, Bne, Bp, l0, Bl, lmin, -, lp, pq, -, -, pm, q2, Bodd, free, grid, short, extra,
      -⟩ := lowest_profile skA skB (by exact_mod_cast hE) (by exact_mod_cast mN)
        (by exact_mod_cast nN) p0 q0 hp₀ data.gcdY aQ amin bt bmin (by exact_mod_cast data.order)
  -- the two diagonals of the profile
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, (d : ℤ) = l := ⟨l.toNat, Int.toNat_of_nonneg l0.le⟩
  have d0 : 0 < d := by exact_mod_cast l0
  have : NeZero d := ⟨d0.ne'⟩
  have dm : (d : ℤ) ∣ m := lp.trans pm
  have dQ : (d : ℤ) ∣ Q := lp.trans pq
  have Q0 : 0 < Q := by have := data.order; omega
  have dleQ : d ≤ Q := Nat.le_of_dvd Q0 (by exact_mod_cast dQ)
  have H0 : ((m - n : ℕ) : ℤ) = (m : ℤ) - n := by omega
  have pQ : (p₀.natAbs : ℤ) ≤ Q := Int.le_of_dvd (by exact_mod_cast Q0) pq
  have dp : (d : ℤ) ≤ p₀.natAbs := Int.le_of_dvd p0 lp
  -- the blank `[-H - c, c]`
  have Bshift : ∀ x y : ℤ, (p₀.natAbs : ℤ) ∣ x - y → Bf x = Bf y := by
    intro x y ⟨z, hz⟩
    have := Bp.int_mul z y
    rw [show x = y + z * (p₀.natAbs : ℤ) by rw [mul_comm]; omega]
    exact this
  have B0 : Bf 0 = 0 := by
    by_cases pn : (p₀.natAbs : ℤ) ∣ n
    · exact (grid pn).2.1
    · have : (n : ℤ) < m := by
        have : n ≠ m := fun e => pn (e ▸ pm)
        omega
      rw [← Bshift m 0 (by rw [sub_zero]; exact pm)]
      exact (short this).1 m this.le le_rfl
  have pos : ∀ j : ℤ, 0 < j → j ≤ c → Bf j = 0 := by
    intro j j0 jc
    by_contra ne
    have := extra j j0 (by
      rw [max_eq_left (by exact_mod_cast nm : (n : ℤ) ≤ m), Bshift (m + j) j (by
        rw [add_sub_cancel_right]; exact pm)]
      exact ne)
    rw [max_eq_left (by exact_mod_cast nm : (n : ℤ) ≤ m)] at this
    omega
  have mid : ∀ i : ℤ, -((m - n : ℕ) : ℤ) ≤ i → i ≤ 0 → Bf i = 0 := by
    intro i h1 h2
    rcases eq_or_lt_of_le nm with e | e
    · have : i = 0 := by omega
      rw [this, B0]
    · rw [← Bshift (m + i) i (by rw [add_sub_cancel_right]; exact pm)]
      exact (short (by exact_mod_cast e)).1 _ (by omega) (by omega)
  have Bref : ∀ i : ℤ, Bf (-((m - n : ℕ) : ℤ) - i) = -Bf i := by
    intro i
    rw [← Bshift (n - i) (-((m - n : ℕ) : ℤ) - i) (by
      rw [show (n : ℤ) - i - (-((m - n : ℕ) : ℤ) - i) = m by omega]; exact pm)]
    exact Bodd i
  have blank : ∀ i : ℤ, -(c : ℤ) - (m - n : ℕ) ≤ i → i ≤ c → Bf i = 0 := by
    intro i h1 h2
    rcases lt_or_ge 0 i with i0 | i0
    · exact pos i i0 h2
    rcases le_or_gt (-((m - n : ℕ) : ℤ)) i with i1 | i1
    · exact mid i i1 i0
    have := Bref (-((m - n : ℕ) : ℤ) - i)
    rw [show -((m - n : ℕ) : ℤ) - (-((m - n : ℕ) : ℤ) - i) = i by ring] at this
    rw [this, pos _ (by omega) (by omega), neg_zero]
  -- the room `H + 2c + 3 ≤ d`
  have room : m - n + 2 * c + 3 ≤ d := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp Bne
    have red : ∀ x : ℤ, Bf x ≠ 0 →
        (c : ℤ) < x % d ∧ x % d < (d : ℤ) - (m - n : ℕ) - c ∧ Bf (x % d) = Bf x := by
      intro x hx
      have e : Bf (x % d) = Bf x := by
        have := Bl.int_mul (x / d) (x % d)
        rw [← this]
        congr 1
        have := Int.emod_add_ediv_mul x d
        push_cast
        omega
      have r0 := Int.emod_nonneg x (by omega : (d : ℤ) ≠ 0)
      have r1 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < d)
      refine ⟨?_, ?_, e⟩
      · by_contra c'
        exact hx (e ▸ blank _ (by omega) (by omega))
      · by_contra c'
        have per := Bl (x % d - d)
        rw [sub_add_cancel] at per
        exact hx (e ▸ per ▸ blank _ (by omega) (by omega))
    have x1 : Bf x ≠ 0 := hx
    obtain ⟨u1, u2, u3⟩ := red x x1
    set s := x % (d : ℤ)
    have x2 : Bf (-((m - n : ℕ) : ℤ) - s) ≠ 0 := by
      rw [Bref, u3]
      exact neg_ne_zero.mpr x1
    have y : Bf ((d : ℤ) - (m - n : ℕ) - s) = Bf (-((m - n : ℕ) : ℤ) - s) := by
      have := Bl (-((m - n : ℕ) : ℤ) - s)
      rw [← this]
      congr 1
      ring
    obtain ⟨v1, v2, v3⟩ := red _ (y ▸ x2)
    have ys : (d : ℤ) - (m - n : ℕ) - s < d := by omega
    have ne : s ≠ (d : ℤ) - (m - n : ℕ) - s := by
      intro e
      have : Bf s = -Bf s := by
        conv_lhs => rw [e, y, Bref]
      have two : (2 : HField) * Bf s = 0 := by linear_combination this
      exact (mul_ne_zero two_ne_zero (u3 ▸ x1)) two
    omega
  -- the profile as a list on `ZMod d`
  let g : ZMod d → HField := fun s => Bf ((s.val : ℤ) - (m - n : ℕ))
  have gB : ∀ i : ℤ, g (i : ZMod d) = Bf (i - (m - n : ℕ)) := by
    intro i
    have := Bl.int_mul (i / d) (((i : ZMod d).val : ℤ) - (m - n : ℕ))
    refine this.symm.trans (congrArg Bf ?_)
    rw [ZMod.val_intCast]
    have := Int.emod_add_ediv_mul i d
    push_cast
    omega
  have hm3 : 3 * d ≤ m + c := by omega
  have G_eq : ∀ i : ℕ, m - n < i → i < m → ¬((d : ℤ) ∣ (i : ℤ) - (m - n : ℕ) ∧ d ∣ m - i) →
      ent h.turn.xM (i - (m - n)) (m - i) = g i := by
    intro i hi him hex
    set j := i - (m - n) with hj
    have jn : j < n := by omega
    have val : b (j : ℤ) = ent h.turn.xM j (m - i) := by
      rw [hb, intList_natCast, diagList, ite_eq_left jn.le, show n - j = m - i by omega]
    have rhs : g (i : ZMod d) = Bf j := by
      have := gB (i : ℤ)
      rw [Int.cast_natCast] at this
      rw [this]
      congr 1
      omega
    rw [← val, rhs]
    by_cases pn : (p₀.natAbs : ℤ) ∣ n
    · refine (grid pn).2.2.1 j (by omega) (by exact_mod_cast jn) fun pj => hex ?_
      have dj : (d : ℤ) ∣ j := lp.trans pj
      have e : (i : ℤ) - (m - n : ℕ) = j := by omega
      refine ⟨e ▸ dj, ?_⟩
      have : (d : ℤ) ∣ ((m - i : ℕ) : ℤ) := by
        rw [show ((m - i : ℕ) : ℤ) = n - j by omega]
        exact dvd_sub (lp.trans pn) dj
      exact_mod_cast this
    · exact free pn j (by omega) (by exact_mod_cast jn)
  have X_below : ∀ i j, i + j < m → ent h.xM i j = 0 := fun i j c' =>
    data.vX i j (by omega) (by omega) c'
  have Y_below : ∀ i j, i + j < m - (m - n) → ent h.turn.xM i j = 0 := fun i j c' =>
    data.vY i j (by omega) (by omega) (by omega)
  have a_supp : ∀ i j, i + j = m → ent h.xM i j ≠ 0 → d ∣ i ∧ Q ≤ i ∧ i ≤ m - Q := by
    intro i j e ne
    have im : i ≤ m := by omega
    have ai : diagList (ent h.xM) m i ≠ 0 := by
      rwa [diagList, ite_eq_left im, show m - i = j by omega]
    have ai' : a (i : ℤ) ≠ 0 := by rwa [ha, intList_natCast]
    have mem : (i : ℤ) ∈ AddSubgroup.zmultiples (p₀.natAbs : ℤ) :=
      hp₀ ▸ AddSubgroup.subset_closure ai'
    refine ⟨by exact_mod_cast lp.trans (Int.mem_zmultiples_iff.1 mem),
      by exact_mod_cast amin _ ai', ?_⟩
    have odd := h.diagList_odd (m := m) (i := i) im
    have : a ((m - i : ℕ) : ℤ) ≠ 0 := by
      rw [ha, intList_natCast]
      intro z
      exact ai (neg_eq_zero.mp (odd.symm.trans z))
    have := amin _ this
    omega
  refine ⟨d, ‹_›, Carrier.ofCoequal (d := d) (H := m - n) (Q := Q) h g (by omega) room
    (by exact_mod_cast dm) hm3 Q0 (by have := data.double; omega) (by exact_mod_cast dQ)
    X_below Y_below a_supp data.activeX G_eq ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    by exact_mod_cast dQ, p₀.natAbs, by exact_mod_cast lp, by exact_mod_cast pq,
    by exact_mod_cast pm, by exact_mod_cast q2, hp₀, ?_⟩
  rotate_left 3
  · intro j j0 jn hex
    have val : b (j : ℤ) = ent h.turn.xM j (n - j) := by
      rw [hb, intList_natCast, diagList, ite_eq_left jn.le]
    have rhs : g ((j + (m - n) : ℕ) : ZMod d) = Bf j := by
      have := gB ((j + (m - n) : ℕ) : ℤ)
      rw [Int.cast_natCast] at this
      rw [this]
      congr 1
      omega
    change _ = g _
    rw [← val, rhs]
    by_cases pn : (p₀.natAbs : ℤ) ∣ n
    · refine (grid pn).2.2.1 j (by omega) (by exact_mod_cast jn) fun pj => ?_
      have H0' : m - n = 0 := by
        have : p₀.natAbs ∣ m - n := Nat.dvd_sub (by exact_mod_cast pm) (by exact_mod_cast pn)
        exact Nat.eq_zero_of_dvd_of_lt this (by
          have : (d : ℤ) ≤ p₀.natAbs := dp
          omega)
      exact hex H0' (by exact_mod_cast pj)
    · exact free pn j (by omega) (by exact_mod_cast jn)
  · intro u hu
    have per : Periodic Bf (u.val : ℤ) := by
      intro x
      have := hu ((x + (m - n : ℕ) : ℤ) : ZMod d)
      rw [show ((x + (m - n : ℕ) : ℤ) : ZMod d) + u = ((x + (m - n : ℕ) + u.val : ℤ) : ZMod d) by
        rw [Int.cast_add _ (u.val : ℤ), Int.cast_natCast, ZMod.natCast_zmod_val], gB, gB] at this
      rw [add_sub_cancel_right] at this
      rwa [show x + (m - n : ℕ) + u.val - (m - n : ℕ) = x + u.val by ring] at this
    have dvd : d ∣ u.val := by exact_mod_cast lmin _ per
    exact (ZMod.val_eq_zero u).mp (Nat.eq_zero_of_dvd_of_lt dvd (ZMod.val_lt u))
  · intro s
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective s
    rw [show ((m - n : ℕ) : ZMod d) - (i : ZMod d) = (((m - n : ℕ) - i : ℤ) : ZMod d) by
      rw [Int.cast_sub, Int.cast_natCast], gB, gB]
    rw [show ((m - n : ℕ) : ℤ) - i - (m - n : ℕ) = -i by ring,
      show -i = -((m - n : ℕ) : ℤ) - (i - (m - n : ℕ)) by ring, Bref]
  · intro i h1 h2
    rw [gB]
    exact blank _ (by omega) (by omega)

/-- **The second reading on the grid of the slice**: if both indices of `Y'` are multiples of
`k` through the span, so is the lag `v_Y` of the second reading (`subsec:alternating`, "on the
`h`-grid the true pivot gives `h ∣ v_Y`"). -/
theorem turned_lag_on_grid {F B : Diagram} {N m n Q t D q₀ k : ℕ} {h : Coequal F B N}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀) {X' Y' : ℕ → ℕ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (grid : ∀ i j, i + j ≤ N → Y' i j ≠ 0 → k ∣ i ∧ k ∣ j) :
    ∃ v, 0 < v ∧ k ∣ v ∧ (∀ i < v, ∀ j ≤ N, ent h.turn.xM i j = 0) ∧
      ∃ j, v + j ≤ N ∧ ent h.turn.xM v j ≠ 0 := by
  classical
  have : D < N := by
    have := data.lag_le
    have := data.double
    have := data.mN
    omega
  obtain ⟨v, v0, vN, -, -, rows, j₀, j₀N, j₀ne⟩ :=
    h.turn.exists_pivot_row cutWindow (isNonrotationPair_rotate_right pair).not_same
  refine ⟨v, v0, ?_, rows, j₀, j₀N, j₀ne⟩
  have ex : ∃ j, ent h.turn.xM v j ≠ 0 := ⟨j₀, j₀ne⟩
  set j := Nat.find ex with hj
  have jne : ent h.turn.xM v j ≠ 0 := Nat.find_spec ex
  have jle : j ≤ j₀ := Nat.find_min' ex j₀ne
  have jN : v + j ≤ N := by omega
  have entY : ∀ a b : Fin (N + 1), ent h.turn.xM a.val b.val = h.turn.xM a b := fun a b => by
    rw [ent_of_lt _ a.isLt b.isLt]
  obtain ⟨Φ, hΦ, eΦ⟩ := changed_matrix h.turn.xM entY (changed_swap ch)
  have piv := pivot_preserved hΦ (M := h.turn.xM) ⟨v, by omega⟩ ⟨j, by omega⟩
    (fun a b c => by
      have := rows a.val c b.val (by omega)
      rwa [entY] at this) (fun l c => by
      have := Nat.find_min ex (show l.val < j from c)
      rw [not_not, ent_of_lt _ (by omega : v < N + 1) l.isLt] at this
      exact this)
  refine (grid v j jN ?_).1
  rw [show Y' v j = _ from eΦ ⟨v, by omega⟩ ⟨j, by omega⟩, piv]
  rwa [ent_of_lt _ (by omega : v < N + 1) (by omega : j < N + 1)] at jne

/-! ## The two alternatives of `lem:whole-layer` on the pair -/

/-- The pivot row at the lag of the entry. -/
private theorem entry_pivot {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀) :
    (∀ i < D, ∀ j ≤ N, ent h.xM i j = 0) ∧ ∃ j, D + j ≤ N ∧ ent h.xM D j ≠ 0 := by
  obtain ⟨D', -, -, hu, hune, rows, row⟩ := h.exists_pivot_row cutWindow pair.not_same
  have e : D' = D := by
    rcases lt_trichotomy D' D with c' | c' | c'
    · exact absurd (data.lag_eq D' c') hune
    · exact c'
    · exact absurd (hu D c') data.lag_ne
  subst e
  exact ⟨rows, row⟩

/-- `lem:whole-layer` at `D = Q`: the vanishing alternative. -/
private theorem lower_of_noDrop {F B : Diagram} {m c n t D q₀ d : ℕ} [NeZero d]
    (pair : IsNonrotationPair F B) (h : Coequal F B (m + c)) (data : Entry h m n D t D q₀)
    (S : Carrier HField d) (Sm : S.m = m) (Sc : S.c = c) (SX : S.X = ent h.xM) (dQ : d ∣ D) :
    ∃ S' : Carrier HField d, S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧ S'.g = S.g ∧
      Changed S.X S.Y S'.X S'.Y ∧ S'.Lower (S.c + 1) := by
  obtain ⟨S', e1, e2, e3, e4, e5, ch, alt⟩ := whole_layer_carrier S
  have entE : ∀ i j : Fin (m + c + 1), S.X i.val j.val = h.xM i j := fun i j => by
    rw [SX, ent_of_lt _ i.isLt j.isLt]
  obtain ⟨Φ, hΦ, eΦ⟩ := changed_matrix h.xM entE ch
  rcases alt with low | ⟨r, hr, hrc, low, alt⟩
  · exact ⟨S', e1, e2, e3, e4, e5, ch, low⟩
  exfalso
  obtain ⟨⟨i, i1, i2, ne⟩, value, -, k, -, kd, kdvd, -, per, -, -, -, -⟩ := alt
  set L := S'.layer r hr hrc low with hL
  have Lm : L.m = m := by change (S'.m : ℤ) = m; rw [e1, Sm]
  have Lr : L.r = r := rfl
  have rows := rows_preserved hΦ (M := h.xM) (R := D) (fun a b c' => by
    have := (entry_pivot pair data).1 a.val c' b.val (by omega)
    rwa [ent_of_lt _ a.isLt b.isLt] at this)
  have Q0 : 0 < D := data.lag_pos
  have dleQ : d ≤ D := Nat.le_of_dvd Q0 dQ
  have k0 : 0 < k := Nat.pos_of_ne_zero fun z => by
    subst z
    have := Nat.eq_zero_of_zero_dvd kdvd
    exact NeZero.ne d this
  set i' : ℤ := (m : ℤ) - D + 1 + (i - ((m : ℤ) - D + 1)) % k with hi'
  have r0 := Int.emod_nonneg (i - ((m : ℤ) - D + 1)) (by omega : (k : ℤ) ≠ 0)
  have r1 := Int.emod_lt_of_pos (i - ((m : ℤ) - D + 1)) (by omega : (0 : ℤ) < k)
  have double := data.double
  have rc : r ≤ c := by omega
  have same : L.x i' = L.x i := by
    rw [value i' (by omega) (by omega), value i i1 i2]
    have P : Periodic L.strip.F (k : ZMod d) := per
    have := P.int_mul (-((i - ((m : ℤ) - D + 1)) / k)) ((i - L.H : ℤ) : ZMod d)
    rw [← this]
    congr 1
    have key : i' - L.H = i - L.H + -((i - ((m : ℤ) - D + 1)) / k) * k := by
      have := Int.emod_add_ediv_mul (i - ((m : ℤ) - D + 1)) k
      rw [hi']
      linear_combination this
    rw [key]
    push_cast
    ring
  refine ne (same ▸ ?_)
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = m - i' := ⟨((m : ℤ) - i').toNat, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = i' + r := ⟨(i' + r).toNat, by omega⟩
  have uD : u < D := by omega
  change S'.ext S'.X ((S'.m : ℤ) - i') (i' + r) = 0
  rw [e1, Sm, ← hu, ← hv, S'.ext_nat _ _ _ (by omega) (by omega),
    show S'.X u v = _ from eΦ ⟨u, by omega⟩ ⟨v, by omega⟩]
  exact rows _ _ uD

/-- **`WholeLayerNoDropStatement`**: at `D = Q` every positive carrier layer through cost `N - m`
vanishes after a common change of variable. -/
theorem wholeLayerNoDrop : WholeLayerNoDropStatement := by
  intro N _ _ F B pair h m n Q t D q₀ hm nm hD _ data
  subst hD
  obtain ⟨c, rfl⟩ : ∃ c, N = m + c := ⟨N - m, by omega⟩
  obtain ⟨d, _, S, Sm, Sc, -, -, SX, -, dQ, -⟩ := exists_carrier_of_entry h data nm
  obtain ⟨S', e1, -, e3, -, -, ch, low⟩ := lower_of_noDrop pair h data S Sm Sc SX dQ
  have entE : ∀ i j : Fin (m + c + 1), S.X i.val j.val = h.xM i j := fun i j => by
    rw [SX, ent_of_lt _ i.isLt j.isLt]
  obtain ⟨Φ, hΦ, eΦ⟩ := changed_matrix h.xM entE ch
  refine ⟨Φ, hΦ.1, hΦ.2, fun i j h1 h2 => ?_⟩
  rw [← eΦ]
  exact low i.val (by omega) j.val (by omega) (by omega) (by omega)

/-! ## `subsec:no-drop` on the box of the first total -/

private theorem changed_rows {X Y X' Y' : ℕ → ℕ → HField} {R : ℕ}
    (hX : ∀ i < R, ∀ j, X i j = 0) (c : Changed X Y X' Y') : ∀ i < R, ∀ j, X' i j = 0 := by
  induction c with
  | refl => exact hX
  | step θ r _ _ ih => exact fun i hi j => substXY_row ih hi j

private theorem changed_rows_snd {X Y X' Y' : ℕ → ℕ → HField} {R : ℕ}
    (hY : ∀ i < R, ∀ j, Y i j = 0) (c : Changed X Y X' Y') : ∀ i < R, ∀ j, Y' i j = 0 := by
  induction c with
  | refl => exact hY
  | step θ r _ _ ih => exact fun i hi j => substXY_row ih hi j

/-- The rows below a vanishing principal square of a list `x` vanish: the field
`TopData.prefix_rows`, at `q = p`. -/
def PrefixRows (N p : ℤ) (x : ℕ → ℤ → HField) : Prop :=
  ∀ c : ℕ, (c : ℤ) < p →
    (∀ (u : ℕ) i, 0 < u → u ≤ c → p ≤ i → i + u ≤ N - p → x u i = 0) →
    ∀ (u : ℕ) (l : ℤ), 0 < l → l ≤ c → x u (N - p - l) = 0

/-- **The lists of `subsec:no-drop`**: at `D = Q` with an interior active pair there are a common
change of variable `X'`, `Y'` leaving no layer in `(m, N]`, and a substitution `φ`, such that the
lists on the box of side `m` satisfy `TopLists`, once the rows below a vanishing principal square
vanish (a premise only when the leading divisor `p` is the lag). -/
theorem exists_boxLists_with_carrier_fields {F B : Diagram} {N m n Q t q₀ : ℕ}
    (pair : IsNonrotationPair F B)
    (h : Coequal F B N) (data : Entry h m n Q t Q q₀) (mN : m < N) (nm : n ≤ m)
    (hint : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (p d : ℕ) (G : ℤ → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ PowerSeries.coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) m))) =
        AddSubgroup.zmultiples (p : ℤ) ∧
      (∀ u, 0 < u → u < p → substXY φ X' (m - Q) (Q + u) = 0) ∧
      (m - n + 2 * (N - m) + 3 ≤ d) ∧
      (∀ i : ℤ, -((N - m : ℕ) : ℤ) ≤ i → i ≤ (m - n : ℕ) + (N - m : ℕ) → G i = 0) ∧
      (∃ C : Carrier HField d, C.m = m ∧ C.H = m - n ∧ C.c = N - m ∧
        C.X = X' ∧ C.Y = Y' ∧ ∀ i : ℤ, G i = C.g i) ∧
      ((p = Q → PrefixRows m p (boxX X' m φ)) →
        TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n))) := by
  obtain ⟨c, rfl⟩ : ∃ c, N = m + c := ⟨N - m, by omega⟩
  obtain ⟨d, _, S, Sm, Sc, SH, SQ, SX, SY, dQ, p, dp, pQ, pm, q2, hp, gfree⟩ :=
    exists_carrier_of_entry h data nm
  obtain ⟨S', e1, e2, e3, e4, e5, ch, low⟩ := lower_of_noDrop pair h data S Sm Sc SX dQ
  have ch' : Changed (ent h.xM) (ent h.turn.xM) S'.X S'.Y := by
    rw [← SX, ← SY]
    exact ch
  have Q0 : 0 < Q := data.lag_pos
  have Qm : Q ≤ m := by have := data.double; omega
  have p0 : 0 < p := Nat.pos_of_dvd_of_pos pQ Q0
  have d0 : 0 < d := Nat.pos_of_dvd_of_pos dp p0
  have vX0 : ∀ i j, i + j < m → ent h.xM i j = 0 := fun i j c' =>
    data.vX i j (by omega) (by omega) c'
  have vY0 : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j c' =>
    data.vY i j (by have := data.nN; omega) (by have := data.nN; omega) c'
  -- what the changes of variable keep
  have swap : Changed (ent h.turn.xM) (ent h.xM) S'.Y S'.X := changed_swap ch'
  have diagX := changed_diagonal (n := m) vX0 swap
  have diagY := changed_diagonal (n := n) vY0 ch'
  have rowsX : ∀ i < Q, ∀ j, S'.X i j = 0 := changed_rows (fun i hi j => by
    by_cases hj : j ≤ m + c
    · exact (entry_pivot pair data).1 i hi j hj
    · exact dite_eq_right fun c' => hj (by omega)) ch'
  have rowsY : ∀ i < 1, ∀ j, S'.Y i j = 0 := changed_rows_snd (fun i hi j => by
    obtain rfl : i = 0 := by omega
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]) ch'
  have diagm : ∀ i ≤ m, diagList S'.X m i = diagList (ent h.xM) m i := fun i hi => by
    rw [diagList, diagList, ite_eq_left hi, ite_eq_left hi, diagX.2 i (m - i) (by omega)]
  have aQ : diagList S'.X m Q ≠ 0 := by
    rw [diagm Q Qm, diagList, ite_eq_left Qm]
    exact data.activeX
  have grid : ∀ i ≤ m, diagList S'.X m i ≠ 0 → p ∣ i := fun i hi ne => by
    have mem : (i : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) :=
      hp ▸ AddSubgroup.subset_closure (by
        rw [Function.mem_support, intList_natCast, ← diagm i hi]
        exact ne)
    exact_mod_cast Int.mem_zmultiples_iff.1 mem
  have vX : VanishesBelow S'.X m m := fun i j _ _ c' => diagX.1 i j c'
  obtain ⟨φ, h0, h1, hz⟩ :=
    box_normalization (N := m) S'.X S'.X_skew vX Q0 Qm pQ pm aQ grid
  refine ⟨S'.X, S'.Y, φ, p, d, fun i => S'.g (i : ZMod d), ch', ?_, h0, h1, hp, fun u hu hup =>
    hz u hu hup, ?_, ?_, ?_, fun pref => ?_⟩
  · intro i hi j hj c1 c2
    exact low i (by omega) j (by omega) (by omega) (by omega)
  · have hh := S'.hd
    rw [e2, SH, e3, Sc] at hh
    simpa only [Nat.add_sub_cancel_left] using hh
  · intro i lo hi
    apply S'.g_blank i
    · rw [e3, Sc]
      simpa only [Nat.add_sub_cancel_left] using lo
    · rw [e2, SH, e3, Sc]
      simpa only [Nat.add_sub_cancel_left] using hi
  · refine ⟨S', e1.trans Sm, e2.trans SH, ?_, rfl, rfl, fun _ => rfl⟩
    rw [e3, Sc]
    simp
  have sX : ∀ i j, i + j < m → substXY φ S'.X i j = 0 := fun i j c' =>
    substXY_eq_zero diagX.1 c'
  have sY : ∀ i j, i + j < n → substXY φ S'.Y i j = 0 := fun i j c' =>
    substXY_eq_zero diagY.1 c'
  have hrow : ∀ i < Q, ∀ j, substXY φ S'.X i j = 0 := fun i hi j => substXY_row rowsX hi j
  have hrowY : ∀ j, substXY φ S'.Y 0 j = 0 := fun j => substXY_row rowsY Nat.one_pos j
  set H : ℕ := m - n with hH
  have S'H : S'.H = H := by rw [e2, SH]
  have S'c : S'.c = c := by rw [e3, Sc]
  have hHd : H + 2 * c + 3 ≤ d := by
    have := S'.hd
    rwa [S'H, S'c] at this
  have gz : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ H + c → S'.g (i : ZMod d) = 0 := fun i a b =>
    S'.g_blank i (by rwa [S'c]) (by rwa [S'H, S'c])
  have hx0 : ∀ i, boxX S'.X m φ 0 i = -intList (diagList (ent h.xM) m) i := by
    intro i
    by_cases c' : 0 ≤ i ∧ i ≤ m
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le c'.1
      have jm : j ≤ m := by omega
      rw [intList_natCast, boxX, ite_eq_left (by omega), show ((m : ℤ) - j).toNat = m - j by omega,
        show ((j : ℤ) + ((0 : ℕ) : ℤ)).toNat = j by omega,
        substXY_diag h0 h1 diagX.1 (by omega), S'.X_skew, ← diagm j jm, diagList,
        ite_eq_left jm]
    · have : intList (diagList (ent h.xM) m) i = 0 := by
        unfold intList
        split_ifs with i0
        · exact ite_eq_right (by omega)
        · rfl
      rw [this, neg_zero, boxX, ite_eq_right (by omega)]
  exact
    { d_pos := by exact_mod_cast d0
      d_dvd := by exact_mod_cast dp
      p_pos := by exact_mod_cast p0
      p_dvd_N := by exact_mod_cast pm
      p_dvd_q := by exact_mod_cast pQ
      p_le_q := by exact_mod_cast Nat.le_of_dvd Q0 pQ
      room := by exact_mod_cast q2
      H_nonneg := Int.natCast_nonneg _
      H_lt := by omega
      G_periodic := fun i => by simp
      G_least := fun s hs => by
        have := S'.g_per (s : ZMod d) fun x => by
          obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
          rw [← Int.cast_add]
          exact hs i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
      G_odd := fun i => by
        have := S'.g_odd (i : ZMod d)
        rw [S'H] at this
        change S'.g _ = -S'.g _
        rwa [Int.cast_sub, Int.cast_natCast]
      G_blank := fun i a b => gz i (by omega) (by omega)
      x_odd := boxX_skew S'.X S'.X_skew φ
      y_odd := boxY_skew S'.Y S'.Y_skew φ H
      x_supp := fun u i hi => by
        unfold boxX at hi
        split_ifs at hi with c'
        swap
        · exact absurd rfl hi
        constructor
        · by_contra c''
          refine hi ?_
          rw [substXY_skew _ _ S'.X_skew, hrow _ (by omega), neg_zero]
        · by_contra c''
          exact hi (hrow _ (by omega) _)
      y_supp := fun v i hi => by
        unfold boxY at hi
        split_ifs at hi with c'
        swap
        · exact absurd rfl hi
        have a : i ≠ m := fun e => hi (by rw [e, sub_self, Int.toNat_zero, hrowY])
        have b : i + v - H ≠ 0 := fun e => hi (by
          rw [e, Int.toNat_zero, substXY_skew _ _ S'.Y_skew, hrowY, neg_zero])
        omega
      x_zero := fun i hi => by
        rw [hx0, neg_ne_zero] at hi
        have mem : i ∈ AddSubgroup.zmultiples (p : ℤ) := hp ▸ AddSubgroup.subset_closure hi
        exact Int.mem_zmultiples_iff.1 mem
      x_zero_lag := by
        rw [hx0, neg_ne_zero, intList_natCast, diagList, ite_eq_left Qm]
        exact data.activeX
      x_zero_gen := by
        rw [show boxX S'.X m φ 0 = fun i => -intList (diagList (ent h.xM) m) i from funext hx0]
        rw [show (support fun i => -intList (diagList (ent h.xM) m) i)
          = support (intList (diagList (ent h.xM) m)) from support_neg _]
        exact hp
      interior := by
        obtain ⟨a, a1, a2, a3⟩ := hint
        exact ⟨a, by exact_mod_cast a1, by omega, by rwa [hx0, neg_ne_zero, intList_natCast]⟩
      x_norm := fun u hu hup => by
        rw [boxX, ite_eq_left (by omega), show ((m : ℤ) - Q).toNat = m - Q by omega,
          show ((Q : ℤ) + u).toNat = Q + u by omega]
        exact hz u hu (by omega)
      y_zero := fun i i0 im hex => by
        by_cases iH : i < H
        · rw [boxY, ite_eq_right (by omega), gz i (by omega) (by omega), neg_zero]
        obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = i - H := ⟨(i - H).toNat, by omega⟩
        have jn : j ≤ n := by omega
        rw [boxY, ite_eq_left (by omega), show ((m : ℤ) - i).toNat = n - j by omega,
          show (i + ((0 : ℕ) : ℤ) - H).toNat = j by omega,
          substXY_diag h0 h1 diagY.1 (by omega), S'.Y_skew, neg_inj,
          diagY.2 j (n - j) (by omega)]
        by_cases j0 : j = 0
        · rw [j0, gz i (by omega) (by omega)]
          unfold ent
          split_ifs
          exacts [h.turn.xM_zero_row _, rfl]
        by_cases jn' : j = n
        · have : S'.g (i : ZMod d) = 0 := by
            have md : (d : ℤ) ∣ i := by
              have e : i = (m : ℤ) := by omega
              rw [e]
              exact_mod_cast dp.trans pm
            rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 md]
            simpa using gz 0 (by omega) (by omega)
          rw [this, jn', Nat.sub_self]
          unfold ent
          split_ifs
          exacts [h.turn.xM_zero_col _, rfl]
        rw [gfree j (by omega) (by omega) (fun z dj => hex (by omega) (by
          have e : i = (j : ℤ) := by omega
          rw [e]
          exact_mod_cast dj)), e5]
        congr 1
        rw [← Int.cast_natCast]
        congr 1
        omega
      full_sum := fun r _ a j k a0 am j0 jm k0 km hs =>
        box_full_sum (N := m) S'.X S'.Y S'.X_skew
          (fun a ha b hb e he => S'.polarized a (by omega) b (by omega) e (by omega))
          h0 (n := n) (H := H) (by omega) sX sY a0 am j0 jm k0 km hs
      prefix_rows := fun e => pref (by exact_mod_cast e.symm) }

/-- The lists of `subsec:no-drop`, projected from the same selected carrier. -/
theorem exists_boxLists {F B : Diagram} {N m n Q t q₀ : ℕ} (pair : IsNonrotationPair F B)
    (h : Coequal F B N) (data : Entry h m n Q t Q q₀) (mN : m < N) (nm : n ≤ m)
    (hint : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (p d : ℕ) (G : ℤ → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ PowerSeries.coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) m))) =
        AddSubgroup.zmultiples (p : ℤ) ∧
      (∀ u, 0 < u → u < p → substXY φ X' (m - Q) (Q + u) = 0) ∧
      ((p = Q → PrefixRows m p (boxX X' m φ)) →
        TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n))) := by
  obtain ⟨X', Y', φ, p, d, G, ch, low, h0, h1, hp, norm, _, _, _, lists⟩ :=
    exists_boxLists_with_carrier_fields pair h data mN nm hint
  exact ⟨X', Y', φ, p, d, G, ch, low, h0, h1, hp, norm, lists⟩

/-- `subsec:no-drop` at `p = Q`: the rows below a vanishing principal square of the box vanish
(the physical replacement of `lem:principal-prefix`, by the natural heads and
`lem:stopped-power`).  Not proved here. -/
def NoDropRowsStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t Q q₀ →
      (∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) →
      ∀ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField),
        Changed (ent h.xM) (ent h.turn.xM) X' Y' →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0) →
        PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ = 1 →
        AddSubgroup.closure (support (intList (diagList (ent h.xM) m))) =
          AddSubgroup.zmultiples (Q : ℤ) →
        (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) →
        PrefixRows m Q (boxX X' m φ)

/-- `subsec:no-drop` after the lists: given `TopLists` on the box, the periods of
`subsec:all-earlier`, the return to the physical variables and `lem:two-offsets`.  Not proved
here. -/
def NoDropReadStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t Q q₀ →
      (∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) →
      ∀ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (p d : ℕ) (G : ℤ → HField),
        Changed (ent h.xM) (ent h.turn.xM) X' Y' →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0) →
        PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ = 1 →
        AddSubgroup.closure (support (intList (diagList (ent h.xM) m))) =
          AddSubgroup.zmultiples (p : ℤ) →
        (∀ u, 0 < u → u < p → substXY φ X' (m - Q) (Q + u) = 0) →
        TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n)) →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

theorem noDropInterior_of_box (hr : NoDropRowsStatement) (hd : NoDropReadStatement) :
    NoDropInteriorStatement := by
  intro N FM EB F B pair h m n Q t D q₀ mN nm hD lose data _ hint
  subst hD
  obtain ⟨X', Y', φ, p, d, G, ch, low, h0, h1, hp, norm, T⟩ :=
    exists_boxLists pair h data mN nm hint
  refine hd N FM EB F B pair h m n D t q₀ mN nm lose data hint X' Y' φ p d G ch low h0 h1 hp
    norm (T fun e => ?_)
  subst e
  exact hr N FM EB F B pair h m n p t q₀ mN nm lose data hint X' Y' φ ch low h0 h1 hp norm

/-- **`ShorterNoDropStatement`** from the case of an interior active pair alone. -/
theorem shorterNoDrop_of_interior (hI : NoDropInteriorStatement) : ShorterNoDropStatement :=
  shorterNoDrop_of wholeLayerNoDrop hI

/-- `sec:higher` to `sec:terminal-cases`: the case `D < Q` of shorter totals with `m ≥ n`, from
the first nonzero carrier layer `eq:whole-layer`.  `X'`, `Y'` are the matrices after the common
changes of variable, `r` the cost of the layer, `f` its profile and `k` its period.  Not proved
here. -/
def ShorterDropSliceStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n ≤ m → D < Q → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ (r k : ℕ) (f : ℤ → HField), 0 < r → r ≤ N - m →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < m + r → u + v = m + r → X' u v = f (-u)) →
        (∃ u v : ℕ, 0 < u ∧ u + v = m + r ∧ X' u v ≠ 0) →
        (∀ s, f (-r - s) = -f s) → Periodic f k →
        1 < k → D < k → k ∣ m → k ∣ m - n → k ∣ Q → k ∣ q₀ → N - m - r < k →
        (∀ i : ℤ, 1 ≤ i → i ≤ N - m - r → f i = 0) →
        (∀ i : ℤ, -(N - m : ℕ) ≤ i → i ≤ -r - 1 → f i = 0) →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **`ShorterDropStatement`** from the first nonzero carrier layer. -/
theorem shorterDrop_of_slice (hS : ShorterDropSliceStatement) : ShorterDropStatement := by
  intro N FM EB F B pair h m n Q t D q₀ hc lose data
  obtain ⟨hm, nm, hD⟩ := hc
  obtain ⟨c, rfl⟩ : ∃ c, N = m + c := ⟨N - m, by omega⟩
  obtain ⟨d, _, S, Sm, Sc, SH, SQ, SX, SY, dQ, -⟩ := exists_carrier_of_entry h data nm
  obtain ⟨S', e1, e2, e3, e4, -, ch, alt⟩ := whole_layer_carrier S
  have entE : ∀ i j : Fin (m + c + 1), S.X i.val j.val = h.xM i j := fun i j => by
    rw [SX, ent_of_lt _ i.isLt j.isLt]
  obtain ⟨Φ, hΦ, eΦ⟩ := changed_matrix h.xM entE ch
  obtain ⟨rows0, j₀, j₀N, j₀ne⟩ := entry_pivot pair data
  have Dc : D < m + c := by have := data.lag_le; have := data.double; omega
  have mpos : 0 < m := by have := data.double; omega
  have rowsM : ∀ a b : Fin (m + c + 1), a.val < D → h.xM a b = 0 := fun a b c' => by
    have := rows0 a.val c' b.val (by omega)
    rwa [ent_of_lt _ a.isLt b.isLt] at this
  rcases alt with low | ⟨r, hr, hrc, low, alt⟩
  · exfalso
    -- the first nonzero row survives the change of variable
    have ex : ∃ j, ent h.xM D j ≠ 0 := ⟨j₀, j₀ne⟩
    classical
    set j := Nat.find ex with hj
    have jne : ent h.xM D j ≠ 0 := Nat.find_spec ex
    have jle : j ≤ j₀ := Nat.find_min' ex j₀ne
    have jN : D + j ≤ m + c := by omega
    have piv := pivot_preserved hΦ (M := h.xM) ⟨D, by omega⟩ ⟨j, by omega⟩
      (fun a b c' => rowsM a b c') (fun l c' => by
        have := Nat.find_min ex (show l.val < j from c')
        rw [not_not, ent_of_lt _ (by omega : D < m + c + 1) l.isLt] at this
        exact this)
    have ne' : S'.X D j ≠ 0 := by
      rw [show S'.X D j = _ from eΦ ⟨D, by omega⟩ ⟨j, by omega⟩, piv]
      rwa [ent_of_lt _ (by omega : D < m + c + 1) (by omega : j < m + c + 1)] at jne
    rcases lt_trichotomy (D + j) m with c' | c' | c'
    · exact ne' (S'.X_below D j (by omega))
    · have := (S'.a_supp D j (by omega) ne').2.1
      omega
    · exact ne' (low D (by omega) j (by omega) (by omega) (by omega))
  obtain ⟨⟨i, i1, i2, ne⟩, value, skew, k, k1, kd, kdvd, kH, per, kmin, far, blank1, blank2⟩ := alt
  set L := S'.layer r hr hrc low with hL
  have Lm : L.m = m := by change (S'.m : ℤ) = m; rw [e1, Sm]
  have Lr : L.r = r := rfl
  have LH : L.H = (m - n : ℕ) := by change (S'.H : ℤ) = (m - n : ℕ); rw [e2, SH]
  have Lc : L.c = c := by change (S'.c : ℤ) = c; rw [e3, Sc]
  have rc : r ≤ c := by omega
  have dm : d ∣ m := by have := S.hdm; rwa [Sm] at this
  have km : k ∣ m := kdvd.trans dm
  let f : ℤ → HField := fun s => L.strip.F ((s - L.H : ℤ) : ZMod d)
  have P : Periodic L.strip.F (k : ZMod d) := per
  have fper : Periodic f k := fun s => by
    change L.strip.F _ = L.strip.F _
    rw [← P ((s - L.H : ℤ) : ZMod d)]
    congr 1
    push_cast
    ring
  have slice : ∀ u v : ℕ, 0 < u → u < m + r → u + v = m + r → S'.X u v = f (-u) := by
    intro u v u0 um uv
    have val := value ((m : ℤ) - u) (by omega) (by omega)
    have lhs : L.x ((m : ℤ) - u) = S'.X u v := by
      change S'.ext S'.X ((S'.m : ℤ) - (m - u)) (m - u + r) = _
      rw [e1, Sm, show (m : ℤ) - (m - u) = u by ring,
        show (m : ℤ) - u + r = (v : ℤ) by omega, S'.ext_nat _ _ _ (by omega) (by omega)]
    rw [← lhs, val]
    change _ = L.strip.F _
    congr 1
    have z : (m : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dm
    push_cast
    rw [z]
    ring
  have fskew : ∀ s, f (-r - s) = -f s := by
    intro s
    have h1 := skew (s : ZMod d)
    change L.strip.F _ = -L.strip.F _
    rw [show ((-(r : ℤ) - s - L.H : ℤ) : ZMod d) = -(L.r : ZMod d) - (s : ZMod d) - L.H by
        rw [Lr]
        push_cast
        ring,
      show ((s - L.H : ℤ) : ZMod d) = (s : ZMod d) - L.H by push_cast; ring]
    exact h1
  -- the period exceeds the lag
  obtain ⟨u, u0, uk, fu⟩ : ∃ u : ℕ, 0 < u ∧ u < k ∧ f (-u) ≠ 0 := by
    have fi : f i ≠ 0 := by
      change L.strip.F _ ≠ 0
      rw [← value i i1 i2]
      exact ne
    by_contra c'
    push Not at c'
    have zero : ∀ s : ℤ, ¬(k : ℤ) ∣ s → f s = 0 := by
      intro s hs
      have r0 := Int.emod_nonneg (-s) (by omega : (k : ℤ) ≠ 0)
      have r1 := Int.emod_lt_of_pos (-s) (by omega : (0 : ℤ) < k)
      have r2 : (-s) % (k : ℤ) ≠ 0 := fun z =>
        hs (dvd_neg.mp (Int.dvd_of_emod_eq_zero z))
      have := c' ((-s) % (k : ℤ)).toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg r0] at this
      rw [← fper.int_mul (-((-s) / k)) (-((-s) % k))] at this
      refine (congrArg f ?_).trans this
      rw [Int.cast_id, Int.emod_def]
      ring
    have atmul : ∀ s : ℤ, (k : ℤ) ∣ s → f s = f 0 := by
      intro s ⟨q, hq⟩
      have := fper.int_mul q 0
      rw [zero_add] at this
      rw [hq, mul_comm]
      exact this
    have f0 : f 0 ≠ 0 := by
      by_cases hs : (k : ℤ) ∣ i
      · rwa [atmul i hs] at fi
      · exact absurd (zero i hs) fi
    -- the value at `0` is its own negative
    have kr : (k : ℤ) ∣ r := by
      by_contra nk
      have := fskew 0
      rw [sub_zero, zero (-r) (by simpa using nk)] at this
      exact f0 (neg_eq_zero.mp this.symm)
    have := fskew 0
    rw [sub_zero, atmul (-r) (dvd_neg.mpr kr)] at this
    have two : (2 : HField) * f 0 = 0 := by linear_combination this
    exact (mul_ne_zero two_ne_zero f0) two
  have kle : k ≤ m := Nat.le_of_dvd mpos km
  have Dk : D < k := by
    have key := slice u (m + r - u) u0 (by omega) (by omega)
    have um : u ≤ m + r := by omega
    by_contra c'
    refine fu (key ▸ ?_)
    rw [show S'.X u (m + r - u) = _ from eΦ ⟨u, by omega⟩ ⟨m + r - u, by omega⟩]
    exact rows_preserved hΦ rowsM _ _ (show u < D by omega)
  -- the period divides the support divisor of the second diagonal
  have kq : k ∣ q₀ := by
    have Fne : L.strip.F ≠ 0 := fun z => ne (by
      rw [value i i1 i2, z, Pi.zero_apply])
    obtain ⟨-, -, -, -, per', -, -⟩ := positive_excess cyclicSeparation L.strip
    obtain ⟨k', -, -, -, -, per'', min', supp, -⟩ := per' Fne
    have kk : k' = k := Nat.dvd_antisymm (min' k per) (kmin k' per'')
    have le : AddSubgroup.closure (support (intList (diagList (ent h.turn.xM) n)))
        ≤ AddSubgroup.zmultiples (k : ℤ) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      obtain ⟨j, rfl, hj⟩ := intList_ne hx
      have jn : j ≤ n := by
        by_contra c'
        exact hj (ite_eq_right c')
      rw [diagList, ite_eq_left jn] at hj
      have C : L.strip.C j = ent h.turn.xM j (n - j) := by
        change S'.ext S'.Y ((j : ℤ) + L.H - S'.H) (S'.m - ((j : ℤ) + L.H)) = _
        have diag := (changed_diagonal (n := n) (Y := S.Y) (fun a b c' => by
          rw [SY]; exact data.vY a b (by omega) (by omega) c') ch).2 j (n - j) (by omega)
        rw [LH, e2, SH, e1, Sm, show (j : ℤ) + (m - n : ℕ) - (m - n : ℕ) = (j : ℤ) by ring,
          show (m : ℤ) - ((j : ℤ) + (m - n : ℕ)) = ((n - j : ℕ) : ℤ) by omega,
          S'.ext_nat _ _ _ (by omega) (by omega), diag, SY]
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff, ← kk]
      exact supp j (C ▸ hj)
    rw [data.gcdY] at le
    have := le (AddSubgroup.mem_zmultiples (q₀ : ℤ))
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  refine hS (m + c) FM EB F B pair h m n Q t D q₀ hm nm hD lose data S'.X S'.Y
    (by rw [← SX, ← SY]; exact ch) r k f hr (by omega)
    (fun a ha b hb h1 h2 => low a (by omega) b (by omega) (by omega) (by omega)) slice
    ⟨u, m + r - u, u0, by omega, by rw [slice u _ u0 (by omega) (by omega)]; exact fu⟩
    fskew fper k1 Dk km (by rw [LH] at kH; exact_mod_cast kH) (kdvd.trans dQ) kq
    (by omega) (fun s s1 s2 => blank1 s s1 (by omega)) (fun s s1 s2 => blank2 s (by omega)
      (by omega))

end SkewExistenceAyb.Induction
