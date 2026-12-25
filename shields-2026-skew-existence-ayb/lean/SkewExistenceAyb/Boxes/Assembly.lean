/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Failure
import SkewExistenceAyb.Signal.Substitution

/-!
# The assembly of `prop:two-boxes`

`prop:two-boxes` (`TwoBoxesStatement`, with its clause on the centered profile) from three
statements about the matrices of the pair, proved in `GridStep`, `Centre` and `Larger`:

* `GridStepStatement`: the clearing of earlier products (`subsec:component-projection`,
  `eq:old-regular`);
* `CentreStatement`: a first failure at equal centers, `δ = 0`;
* `LargerBoxStatement`: the passage from total `n` to the span (`subsec:extra-strip`,
  `subsec:pulse-padding`).

Proved here: the normalizing change of variable, the induction on the grade and on the period,
the restart at the next period with its new leading cycle, the vanished-average case, and the
conclusion when `n = N`.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N} {W : ℤ → HField}

/-! ## The statement -/

/-- The conclusion of `prop:two-boxes`: `D_X < q₀`, or a grid `P` through the span
(`Induction.Gridded`) which, when reduced, carries a centered profile. -/
def Conclusion (h : Coequal F B N) (m n l D q₀ : ℕ) : Prop :=
  D < q₀ ∨ ∃ (P : ℕ) (_ : NeZero P) (φ : PowerSeries HField), Gridded h m n l D q₀ P φ ∧
    (P < l → ∃ C : ZMod P → HField, C ≠ 0 ∧ (∀ p, Periodic C p → p = 0) ∧
      (∀ y, C (-y) = -C y) ∧ (∀ i : ℕ, 1 ≤ i → i ≤ N - n → C (-i) = 0 ∧ C i = 0) ∧
      ∀ j, 0 < j → j < n → ¬P ∣ j → diagList (ent h.turn.xM) n j = C (j : ZMod P))

/-- **`prop:two-boxes`**, with the clause on the centered profile. -/
def TwoBoxesStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < n → n ≤ N → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W → Conclusion h m n l D q₀

/-- The statement of `Cases/Later.lean`, which omits the clause on the profile. -/
theorem induction_of_twoBoxes (H : TwoBoxesStatement) : Induction.TwoBoxesStatement := by
  intro N FM EB F B pair h m n Q t D q₀ mn nN lose data p l W LD
  rcases H N FM EB F B pair h m n Q t D q₀ mn nN lose data p l W LD with c | ⟨P, -, φ, G, -⟩
  · exact Or.inl c
  · exact Or.inr ⟨P, φ, G⟩

/-! ## The data of the induction -/

/-- The hypotheses of the proposition. -/
structure Setting (h : Coequal F B N) (m n Q t D q₀ p l : ℕ) (W : ℤ → HField) : Prop where
  first : FirstMarkBelow N
  oriented : OrientedBelow N
  pair : IsNonrotationPair F B
  lose : TwoReadingsLose F B
  entry : Entry h m n Q t D q₀
  lt : m < n
  le : n ≤ N
  leading : LeadingData h m n p l W

/-- The original-stop setting: only the data actually used in the local clearing. -/
structure StopSetting (h : Coequal F B N) (m n Q t D q₀ p l : ℕ) (W : ℤ → HField) : Prop where
  pair : IsNonrotationPair F B
  entry : Entry h m n Q t D q₀
  lt : m < n
  leading : LeadingData h m n p l W

/-- The general two-box setting supplies the narrower stop setting. -/
theorem Setting.stopSetting (S : Setting h m n Q t D q₀ p l W) :
    StopSetting h m n Q t D q₀ p l W :=
  ⟨S.pair, S.entry, S.lt, S.leading⟩

/-- The substitution `X'_{m-Q,Q+r} = 0` for `r` off `p ℤ`. -/
def Normalized (N m Q p : ℕ) (X : ℕ → ℕ → HField) : Prop :=
  ∀ r, 1 ≤ r → ¬p ∣ r → m + r ≤ N → X (m - Q) (Q + r) = 0

/-- A common change of variable with the normalization. -/
def Prepared (h : Coequal F B N) (m Q p : ℕ) (X Y : ℕ → ℕ → HField) : Prop :=
  Changed (ent h.xM) (ent h.turn.xM) X Y ∧ Normalized N m Q p X

/-- The grid through total below `s`. -/
def Grid (N L s : ℕ) (X : ℕ → ℕ → HField) : Prop :=
  ∀ u v, u ≤ N → v ≤ N → u + v < s → X u v ≠ 0 → L ∣ u ∧ L ∣ v

/-- The current period: a leading cycle of least period `L`, with `q₀ ∣ L ∣ l`, `t < L`, and
`L ∣ n - m` when reduced. -/
structure Stage (N m n t q₀ l L : ℕ) (X Y : ℕ → ℕ → HField) (C : ZMod L → HField) : Prop where
  profile : Profile N m n X Y L C
  dvd : L ∣ l
  q₀_dvd : q₀ ∣ L
  t_lt : t < L
  reduced : L < l → L ∣ n - m

/-! ## The three steps -/

/-- **The clearing of earlier products** (`gridStep`).  Below a grid, if every entry of total
`m + r` with both exponents off `L ℤ` vanishes, then all entries of that total lie on `L ℤ`. -/
def GridStepStatement : Prop :=
  ∀ (F B : Diagram) (N m n Q t D q₀ p l : ℕ) (W : ℤ → HField) (h : Coequal F B N),
    Setting h m n Q t D q₀ p l W → ∀ X Y, Prepared h m Q p X Y →
    ∀ (L : ℕ) [NeZero L] (C : ZMod L → HField), Stage N m n t q₀ l L X Y C →
    ∀ r, 1 ≤ r → r ≤ n - m → Grid N L (m + r) X →
    (∀ u v, u + v = m + r → ¬L ∣ u → ¬L ∣ v → X u v = 0) → Grid N L (m + r + 1) X

/-- **A first failure at equal centers** (`centre`).  At total `n` an off-grid entry gives
`D_X < q₀` or a strictly smaller period. -/
def CentreStatement : Prop :=
  ∀ (F B : Diagram) (N m n Q t D q₀ p l : ℕ) (W : ℤ → HField) (h : Coequal F B N),
    Setting h m n Q t D q₀ p l W → ∀ X Y, Prepared h m Q p X Y →
    ∀ (L : ℕ) [NeZero L] (C : ZMod L → HField), Stage N m n t q₀ l L X Y C → Grid N L n X →
    (∃ u v, u + v = n ∧ ¬L ∣ u ∧ ¬L ∣ v ∧ X u v ≠ 0) →
    D < q₀ ∨ ∃ (P : ℕ) (_ : NeZero P) (C' : ZMod P → HField), P < L ∧ Stage N m n t q₀ l P X Y C'

/-- **The larger box** (`larger`).  From a grid held through total `n < N`. -/
def LargerBoxStatement : Prop :=
  ∀ (F B : Diagram) (N m n Q t D q₀ p l : ℕ) (W : ℤ → HField) (h : Coequal F B N),
    Setting h m n Q t D q₀ p l W → n < N → ∀ X Y, Prepared h m Q p X Y →
    ∀ (L : ℕ) [NeZero L] (C : ZMod L → HField), Stage N m n t q₀ l L X Y C →
    Grid N L (n + 1) X → Conclusion h m n l D q₀

/-! ## The normalizing substitution -/

/-- The first new coefficient of `(z + θ z^{r+1})^k`. -/
private theorem powC_shift_top (θ : HField) {r : ℕ} (r1 : 1 ≤ r) (k : ℕ) :
    powC (shift θ r) (k + r) k = k * θ := by
  have h0 := constantCoeff_shift θ r
  have h1 := coeff_one_shift θ r1
  induction k with
  | zero =>
    rw [powC, pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega), Nat.cast_zero, zero_mul]
  | succ k ih =>
    have split : (shift θ r) ^ (k + 1)
        = (shift θ r) ^ k * PowerSeries.X
          + PowerSeries.C θ * ((shift θ r) ^ k * PowerSeries.X ^ (r + 1)) := by
      rw [pow_succ]
      conv_lhs => arg 2; rw [shift]
      ring
    have e : k + 1 + r = k + r + 1 := by omega
    have e' : k + r + 1 = k + (r + 1) := by omega
    unfold powC at ih ⊢
    rw [split, map_add, PowerSeries.coeff_C_mul, e, PowerSeries.coeff_succ_mul_X, ih, e',
      PowerSeries.coeff_mul_X_pow]
    have self := powC_self h0 h1 k
    unfold powC at self
    rw [self, Nat.cast_add, Nat.cast_one]
    ring

/-- One step of the substitution on the entry `(m - Q, Q + r)`. -/
private theorem subst_at (θ : HField) {r a b M : ℕ} (r1 : 1 ≤ r) {X : ℕ → ℕ → HField}
    (low : ∀ i j, i ≤ a → j ≤ b + r → i + j < M → X i j = 0) (ab : a + b = M)
    (other : r ≤ a → X (a - r) (b + r) = 0) :
    substXY (shift θ r) X a (b + r) = X a (b + r) + b * θ * X a b := by
  have h0 := constantCoeff_shift θ r
  have h1 := coeff_one_shift θ r1
  have self := powC_self h0 h1
  have outer : ∀ i, i ≤ a → i ≠ a → ∑ j ∈ range (b + r + 1),
      powC (shift θ r) a i * powC (shift θ r) (b + r) j * X i j = 0 := by
    intro i ia ne
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rcases lt_or_ge a (i + r) with c | c
    · rw [powC_shift θ r c, ite_eq_right (Ne.symm ne), zero_mul, zero_mul]
    rcases lt_trichotomy (i + j) M with d | d | d
    · rw [low i j ia (by omega) d, mul_zero]
    · have ei : i = a - r := by omega
      have ej : j = b + r := by omega
      rw [ei, ej, other (by omega), mul_zero]
    · have : b + r < j + r := by omega
      rw [powC_shift θ r this, ite_eq_right (by omega), mul_zero, zero_mul]
  rw [substXY, sum_eq_single a]
  rotate_left
  · intro i hi ne
    rw [mem_range] at hi
    exact outer i (by omega) ne
  · exact fun c => absurd (mem_range.2 (by omega)) c
  simp only [self, one_mul]
  rw [sum_eq_add b (b + r) (by omega)]
  · rw [self, one_mul, powC_shift_top θ r1 b]
    ring
  · intro j hj ⟨j1, j2⟩
    rw [mem_range] at hj
    rcases lt_or_ge (b + r) (j + r) with c | c
    · rw [powC_shift θ r c, ite_eq_right (Ne.symm j2), zero_mul]
    · rw [low a j le_rfl (by omega) (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (by omega)) c
  · exact fun c => absurd (mem_range.2 (by omega)) c

/-- **The normalizing substitution exists.** -/
theorem exists_prepared (S : Setting h m n Q t D q₀ p l W) : ∃ X Y, Prepared h m Q p X Y := by
  have data := S.entry
  have LD := S.leading
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have Qm : Q ≤ m := by have := data.double; omega
  have mem : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i := by
    intro i hi ne
    have : (i : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) :=
      LD.gen ▸ AddSubgroup.subset_closure (by
        rw [mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, diagList,
          ite_eq_left hi]
        exact ne)
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  have pQ : p ∣ Q := mem Q Qm data.activeX
  have pmQ : p ∣ m - Q := Nat.dvd_sub LD.p_dvd pQ
  have main : ∀ K, ∃ X Y, Changed (ent h.xM) (ent h.turn.xM) X Y ∧
      ∀ r, 1 ≤ r → r ≤ K → ¬p ∣ r → m + r ≤ N → X (m - Q) (Q + r) = 0 := by
    intro K
    induction K with
    | zero => exact ⟨_, _, Changed.refl, fun r r1 r0 => by omega⟩
    | succ K ih =>
      obtain ⟨X, Y, c, zero⟩ := ih
      by_cases good : ¬p ∣ K + 1 ∧ m + (K + 1) ≤ N
      swap
      · refine ⟨X, Y, c, fun r r1 rK pr mr => zero r r1 ?_ pr mr⟩
        by_contra c'
        obtain rfl : r = K + 1 := by omega
        exact good ⟨pr, mr⟩
      obtain ⟨R, dX, -⟩ := reduced_of_changed h data.vX data.vY c
      have mN := data.mN
      have aQ : X (m - Q) Q = ent h.xM (m - Q) Q := dX _ _ (by omega) (by omega) (by omega)
      have aQ0 : X (m - Q) Q ≠ 0 := by
        rw [aQ, h.ent_skew]
        have := data.activeX
        exact neg_ne_zero.2 this
      set θ : HField := -X (m - Q) (Q + (K + 1)) / ((Q : HField) * X (m - Q) Q) with hθ
      have r1 : 1 ≤ K + 1 := by omega
      refine ⟨_, _, Changed.step θ (K + 1) r1 c, fun r r1' rK pr mr => ?_⟩
      rcases rK.lt_or_eq with lt | rfl
      · have same : substXY (shift θ (K + 1)) X (m - Q) (Q + r) = X (m - Q) (Q + r) := by
          rw [substXY, sum_eq_single (m - Q), sum_eq_single (Q + r)]
          · rw [powC_shift θ (K + 1) (by omega), powC_shift θ (K + 1) (by omega),
              ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
          · intro j hj ne
            rw [mem_range] at hj
            rcases lt_or_ge (Q + r) (j + (K + 1)) with c' | c'
            · rw [powC_shift θ (K + 1) c', ite_eq_right (Ne.symm ne), mul_zero, zero_mul]
            · rw [R.belowX (m - Q) j (by omega) (by omega) (by omega), mul_zero]
          · exact fun c' => absurd (mem_range.2 (by omega)) c'
          · intro i hi ne
            rw [mem_range] at hi
            refine sum_eq_zero fun j hj => ?_
            rw [mem_range] at hj
            rcases lt_or_ge (m - Q) (i + (K + 1)) with c' | c'
            · rw [powC_shift θ (K + 1) c', ite_eq_right (Ne.symm ne), zero_mul, zero_mul]
            · rw [R.belowX i j (by omega) (by omega) (by omega), mul_zero]
          · exact fun c' => absurd (mem_range.2 (by omega)) c'
        rw [same]
        exact zero r r1' (by omega) pr mr
      · rw [subst_at θ r1 (a := m - Q) (b := Q) (M := m)
            (fun i j hi hj c' => R.belowX i j (by omega) (by omega) c') (by omega)]
        · have Qne : (Q : HField) ≠ 0 := Nat.cast_ne_zero.2 Q0.ne'
          rw [hθ]
          field_simp
          ring
        · intro le
          by_contra ne
          have e := dX (m - Q - (K + 1)) (Q + (K + 1)) (by omega) (by omega) (by omega)
          rw [e] at ne
          have pi := mem (m - Q - (K + 1)) (by omega)
            (by rwa [show m - (m - Q - (K + 1)) = Q + (K + 1) by omega])
          refine pr ?_
          have := Nat.dvd_sub pmQ pi
          rwa [show m - Q - (m - Q - (K + 1)) = K + 1 by omega] at this
  obtain ⟨X, Y, c, zero⟩ := main N
  exact ⟨X, Y, c, fun r r1 pr mr => zero r r1 (by omega) pr mr⟩

/-! ## The restart at the next period -/

/-- **The new leading cycle.**  A nonzero component of period `q`, off whose multiples the cycle is
its lift average, gives a stage at the least period `P` of that average. -/
theorem restart_with_cycle_stop (S : StopSetting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {q P : ℕ} (qL : q < L) (qd : q ∣ L) (qH : q ∣ n - m)
    (avg : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y →
      ((L / q : ℕ) : HField) * C y = ∑ j ∈ range (L / q), C (y - j * q))
    (nonzero : ∃ y : ZMod L, ¬(q : ZMod L) ∣ y ∧ C y ≠ 0) (P3 : 3 ≤ P) (Pq : P < q)
    (Pdq : P ∣ q) (per : ∀ a : ℕ, (∀ y, liftSum q C (y + a) = liftSum q C y) ↔ P ∣ a) :
    ∃ (_ : NeZero P) (C' : ZMod P → HField), Stage N m n t q₀ l P X Y C' ∧
      (∀ z : ZMod P, C' z = liftSum q C (z.val : ZMod L) / ((L / q : ℕ) : HField)) := by
  have data := S.entry
  have prof := St.profile
  have : NeZero P := ⟨by omega⟩
  have q0 : 0 < q := by omega
  set M : ℕ := L / q with hM
  have Mq : M * q = L := Nat.div_mul_cancel qd
  have M0 : (M : HField) ≠ 0 := Nat.cast_ne_zero.2 fun c => by
    rw [c, zero_mul] at Mq
    exact NeZero.ne L Mq.symm
  have Lm := prof.dvd_m
  have qn : q ∣ n := by
    have := dvd_add (qd.trans Lm) qH
    rwa [Nat.add_sub_cancel' S.lt.le] at this
  have PL : P ∣ L := Pdq.trans qd
  set f : ZMod L → HField := liftSum q C with hf
  have pq : Periodic f (q : ZMod L) := liftSum_periodic qd C
  have pP : Periodic f (P : ZMod L) := (per P).2 dvd_rfl
  have desc : ∀ y : ZMod L, ∑ j ∈ range M, C (y - j * q) = f y := by
    intro y
    have r : ∑ j ∈ range M, C (y - j * q) = f (y - ((M - 1 : ℕ) : ZMod L) * q) := by
      rw [← sum_range_reflect]
      change _ = ∑ a ∈ range M, C (y - ((M - 1 : ℕ) : ZMod L) * q + a * q)
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      rw [Nat.cast_sub (show j ≤ M - 1 by omega)]
      ring
    rw [r]
    exact pq.sub_nat_mul_eq (M - 1)
  have off : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y → f y = M * C y := fun y hy => by
    rw [← desc y, ← avg y hy]
  have cn : (n : ZMod L) = ((n / q : ℕ) : ZMod L) * q := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel qn]
  have odd : ∀ y, f (-y) = -f y := by
    intro y
    have e : f ((n : ZMod L) - y) = -f y := by
      rw [← desc y, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← prof.odd]
      congr 1
      ring
    rw [← e, cn, show ((n / q : ℕ) : ZMod L) * q - y = -y + ((n / q : ℕ) : ZMod L) * q by ring]
    exact (pq.nat_mul (n / q) (-y)).symm
  have f0 : f 0 = 0 := by
    have e := odd 0
    rw [neg_zero] at e
    have : (2 : HField) * f 0 = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  set π := ZMod.castHom PL (ZMod P) with hπ
  set C' : ZMod P → HField := fun z => f (z.val : ZMod L) / M with hC'
  have lift : ∀ y : ZMod L, C' (π y) = f y / M := by
    intro y
    have v : (π y).val = y.val % P := by
      have : π y = (y.val : ZMod P) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        rw [map_natCast]
      rw [this, ZMod.val_natCast]
    have e : y = ((y.val % P : ℕ) : ZMod L) + ((y.val / P : ℕ) : ZMod L) * P := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
    simp only [hC', v]
    congr 1
    conv_rhs => rw [e]
    exact (pP.nat_mul _ _).symm
  have πn : ∀ a : ℕ, π a = a := fun a => map_natCast π a
  have C'odd : ∀ z, C' (-z) = -C' z := by
    intro z
    obtain ⟨y, rfl⟩ := ZMod.castHom_surjective PL z
    rw [← hπ, ← map_neg, lift, lift, odd, neg_div]
  -- off `P` the new cycle is the old one
  have dvdq : ∀ j : ℕ, (q : ZMod L) ∣ (j : ZMod L) → q ∣ j := by
    intro j d
    have := map_dvd (ZMod.castHom qd (ZMod q)) d
    rwa [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
      ZMod.natCast_eq_zero_iff] at this
  have value : ∀ j, 0 < j → j < n → ¬P ∣ j → diagList Y n j = C' (j : ZMod P) := by
    intro j j0 jn pj
    have nq : ¬(q : ZMod L) ∣ (j : ZMod L) := fun d => pj (Pdq.trans (dvdq j d))
    have old : ¬L ∣ n - j := fun d => by
      have := Nat.dvd_sub qn (qd.trans d)
      rw [Nat.sub_sub_self jn.le] at this
      exact pj (Pdq.trans this)
    rw [prof.value j j0 jn (Or.inl old), ← πn, lift, off _ nq]
    exact (mul_div_cancel_left₀ _ M0).symm
  have blank : ∀ j : ℕ, 1 ≤ j → j ≤ N - n → C' (-(j : ZMod P)) = 0 := by
    intro j j1 je
    rw [← πn, ← map_neg, lift]
    by_cases d : (q : ZMod L) ∣ -(j : ZMod L)
    · obtain ⟨k, hk⟩ := d
      have e : f (-(j : ZMod L)) = f 0 := by
        rw [hk, ← ZMod.natCast_zmod_val k, mul_comm, ← zero_add ((k.val : ZMod L) * q)]
        exact pq.nat_mul _ _
      rw [e, f0, zero_div]
    · rw [off _ d, prof.blank j j1 je, mul_zero, zero_div]
  have three := prof.three
  have C'least : ∀ a, Periodic C' a → a = 0 := by
    intro a pa
    have : ∀ y, f (y + a.val) = f y := by
      intro y
      have e : π (y + a.val) = π y + a := by
        rw [map_add, map_natCast, ZMod.natCast_zmod_val]
      have := pa (π y)
      rw [← e, lift, lift] at this
      exact (div_left_inj' M0).1 this
    exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt ((per _).1 this) (ZMod.val_lt a))
  -- an exterior value, for `q₀ ∣ P` and `t < P`
  obtain ⟨z, z0, zP, Cz⟩ : ∃ j : ℕ, 0 < j ∧ j < P ∧ C' (j : ZMod P) ≠ 0 := by
    obtain ⟨y, hy, Cy⟩ := nonzero
    have ne : C' (π y) ≠ 0 := by
      rw [lift, off y hy, mul_div_cancel_left₀ _ M0]
      exact Cy
    refine ⟨(π y).val, Nat.pos_of_ne_zero fun c => ne ?_, ZMod.val_lt _,
      by rwa [ZMod.natCast_zmod_val]⟩
    rw [(ZMod.val_eq_zero _).1 c, ← map_zero π, lift, f0, zero_div]
  have zn : z + P < n := by
    have := S.lt
    omega
  have zndvd : ¬P ∣ z := fun d => z0.ne' (Nat.eq_zero_of_dvd_of_lt d zP)
  have bz : diagList (ent h.turn.xM) n z ≠ 0 ∧ diagList (ent h.turn.xM) n (z + P) ≠ 0 := by
    obtain ⟨-, -, dY⟩ := reduced_of_changed h data.vX data.vY pre.1
    have diag : ∀ j ≤ n, diagList Y n j = diagList (ent h.turn.xM) n j := by
      intro j jn
      have := data.nN
      rw [diagList, diagList, ite_eq_left jn, ite_eq_left jn,
        dY j (n - j) (by omega) (by omega) (by omega)]
    constructor
    · rw [← diag z (by omega), value z z0 (by omega) zndvd]
      exact Cz
    · have pz : ¬P ∣ z + P := fun d => zndvd ((Nat.dvd_add_self_right).1 d)
      rw [← diag _ zn.le, value _ (by omega) zn pz, Nat.cast_add, ZMod.natCast_self, add_zero]
      exact Cz
  have q₀P : q₀ ∣ P := by
    have mem : ∀ j : ℕ, diagList (ent h.turn.xM) n j ≠ 0 → q₀ ∣ j := by
      intro j ne
      have : (j : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) :=
        data.gcdY ▸ AddSubgroup.subset_closure (by
          rwa [mem_support, intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast])
      exact_mod_cast Int.mem_zmultiples_iff.1 this
    exact (Nat.dvd_add_right (mem _ bz.1)).1 (mem _ bz.2)
  have tP : t < P := by
    refine lt_of_le_of_lt (not_lt.1 fun c => bz.1 ?_) zP
    rw [diagList, ite_eq_left (by omega : z ≤ n)]
    exact data.minY z c
  have Pn : P ∣ n := Pdq.trans qn
  refine ⟨this, C', ⟨?_, PL.trans St.dvd, q₀P, tP, fun _ => Nat.dvd_sub Pn (PL.trans Lm)⟩,
    fun z => rfl⟩
  refine
    { least := C'least
      odd := fun r => ?_
      dvd_m := PL.trans Lm
      three := by omega
      grid := fun u v hu hv uv ne => ?_
      value := fun j j0 jn cond => value j j0 jn fun d => ?_
      blank := blank }
  · rw [(ZMod.natCast_eq_zero_iff n P).2 Pn, zero_sub, C'odd]
  · obtain ⟨a, b⟩ := prof.grid u v hu hv uv ne
    exact ⟨PL.trans a, PL.trans b⟩
  · rcases cond with c | c
    · exact c (Nat.dvd_sub Pn d)
    · exact j0.ne' (Nat.eq_zero_of_dvd_of_lt d c)

/-- The restart with its averaging formula, in the general two-box setting. -/
theorem restart_with_cycle (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {q P : ℕ} (qL : q < L) (qd : q ∣ L) (qH : q ∣ n - m)
    (avg : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y →
      ((L / q : ℕ) : HField) * C y = ∑ j ∈ range (L / q), C (y - j * q))
    (nonzero : ∃ y : ZMod L, ¬(q : ZMod L) ∣ y ∧ C y ≠ 0) (P3 : 3 ≤ P) (Pq : P < q)
    (Pdq : P ∣ q) (per : ∀ a : ℕ, (∀ y, liftSum q C (y + a) = liftSum q C y) ↔ P ∣ a) :
    ∃ (_ : NeZero P) (C' : ZMod P → HField), Stage N m n t q₀ l P X Y C' ∧
      (∀ z : ZMod P, C' z = liftSum q C (z.val : ZMod L) / ((L / q : ℕ) : HField)) :=
  restart_with_cycle_stop S.stopSetting pre St qL qd qH avg nonzero P3 Pq Pdq per

/-- The new leading cycle, forgetting its explicit averaging formula. -/
theorem restart (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {q P : ℕ} (qL : q < L) (qd : q ∣ L) (qH : q ∣ n - m)
    (avg : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y →
      ((L / q : ℕ) : HField) * C y = ∑ j ∈ range (L / q), C (y - j * q))
    (nonzero : ∃ y : ZMod L, ¬(q : ZMod L) ∣ y ∧ C y ≠ 0) (P3 : 3 ≤ P) (Pq : P < q)
    (Pdq : P ∣ q) (per : ∀ a : ℕ, (∀ y, liftSum q C (y + a) = liftSum q C y) ↔ P ∣ a) :
    ∃ (_ : NeZero P) (C' : ZMod P → HField), Stage N m n t q₀ l P X Y C' := by
  obtain ⟨p0, C', stage, _⟩ := restart_with_cycle S pre St qL qd qH avg nonzero P3 Pq Pdq per
  exact ⟨p0, C', stage⟩

/-! ## The conclusion at `n = N` -/

/-- The first nonzero entry of the row `D` is unchanged by a common change of variable. -/
private theorem pivot_entry (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (c : Changed (ent h.xM) (ent h.turn.xM) X Y) : ∃ j, D + j ≤ N ∧ X D j ≠ 0 := by
  classical
  have data := S.entry
  obtain ⟨D', -, -, hu, hune, rows, j₀, hj₀, ne₀⟩ :=
    h.exists_pivot_row cutWindow S.pair.not_same
  have e : D' = D := by
    rcases lt_trichotomy D' D with c' | c' | c'
    · exact absurd (data.lag_eq D' c') hune
    · exact c'
    · exact absurd (hu D c') data.lag_ne
  rw [e] at rows hj₀ ne₀
  have ex : ∃ j, ent h.xM D j ≠ 0 := ⟨j₀, ne₀⟩
  set j := Nat.find ex with hj
  have jne : ent h.xM D j ≠ 0 := Nat.find_spec ex
  have jj : j ≤ j₀ := Nat.find_min' ex ne₀
  have below : ∀ q < j, ent h.xM D q = 0 := fun q hq => not_not.1 (Nat.find_min ex hq)
  have base : ∀ i < D, ∀ k, ent h.xM i k = 0 := by
    intro i hi k
    by_cases hk : k ≤ N
    · exact rows i hi k hk
    · exact dite_eq_right fun c' => hk (by omega)
  have keep : (∀ i < D, ∀ k, X i k = 0) ∧ (∀ q < j, X D q = 0) ∧ X D j = ent h.xM D j := by
    clear jne
    induction c with
    | refl => exact ⟨base, below, rfl⟩
    | @step X₁ Y₁ θ r hr _ ih =>
      obtain ⟨a, b, c⟩ := ih
      have h0 := constantCoeff_shift θ r
      have h1 := coeff_one_shift θ hr
      have row : ∀ k, (∀ q < k, X₁ D q = 0) → substXY (shift θ r) X₁ D k = X₁ D k := by
        intro k low
        rw [substXY, sum_eq_single D, sum_eq_single k, powC_self h0 h1, powC_self h0 h1, one_mul,
          one_mul]
        · intro q hq ne
          rw [mem_range] at hq
          rw [low q (by omega), mul_zero]
        · exact fun c' => absurd (mem_range.2 (by omega)) c'
        · intro i hi ne
          rw [mem_range] at hi
          exact sum_eq_zero fun q _ => by rw [a i (by omega), mul_zero]
        · exact fun c' => absurd (mem_range.2 (by omega)) c'
      refine ⟨fun i hi k => substXY_row a hi k, fun q hq => ?_, ?_⟩
      · rw [row q (fun q' hq' => b q' (by omega)), b q hq]
      · rw [row j b, c]
  exact ⟨j, by omega, keep.2.2 ▸ jne⟩

/-- **A grid through the span** is a `Gridded` period. -/
theorem gridded_of (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) (grid : Grid N L (N + 1) X) :
    ∃ φ : PowerSeries HField, Gridded h m n l D q₀ L φ := by
  have data := S.entry
  have prof := St.profile
  obtain ⟨φ, tang, sub⟩ := Signal.changed_eq_subst pre.1
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun c => data.activeY ?_
    have R := (reduced_of_changed h data.vX data.vY Changed.refl).1
    rw [c, R.rowY]
  have DL : L ∣ D := by
    obtain ⟨j, hj, ne⟩ := pivot_entry S pre.1
    exact (grid D j (by omega) (by omega) (by omega) ne).1
  have lag : ∃ v < L, (∀ i < v, ∀ j ≤ N, ent h.turn.xM i j = 0) ∧
      ∃ j, v + j ≤ N ∧ ent h.turn.xM v j ≠ 0 := by
    have ne : ¬IsTranslate F (rotate B) := (isNonrotationPair_rotate_right S.pair).not_same
    obtain ⟨v, -, -, -, -, rows, row⟩ := h.turn.exists_pivot_row cutWindow ne
    have vt : v ≤ t := by
      by_contra c
      have := data.nN
      exact data.activeY (rows t (by omega) (n - t) (by omega))
    exact ⟨v, lt_of_le_of_lt vt St.t_lt, rows, row⟩
  refine ⟨φ, St.dvd, St.q₀_dvd, DL, lag, tang.1, tang.2, fun i j ij ne => ?_, St.reduced⟩
  rw [← sub] at ne
  exact grid i j (by omega) (by omega) (by omega) ne

/-- **A grid through the span gives the conclusion**, with the centered cycle when reduced. -/
theorem conclude (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) (grid : Grid N L (N + 1) X) :
    Conclusion h m n l D q₀ := by
  have data := S.entry
  have prof := St.profile
  obtain ⟨φ, G⟩ := gridded_of S pre St grid
  refine Or.inr ⟨L, ‹_›, φ, G, fun Ll => ?_⟩
  have Ln : L ∣ n := by
    have := dvd_add prof.dvd_m (St.reduced Ll)
    rwa [Nat.add_sub_cancel' S.lt.le] at this
  have odd : ∀ y, C (-y) = -C y := fun y => by
    have := prof.odd y
    rwa [(ZMod.natCast_eq_zero_iff n L).2 Ln, zero_sub] at this
  refine ⟨C, fun c => ?_, prof.least, odd, fun i i1 ie => ?_, fun j j0 jn pj => ?_⟩
  · have t0 : 0 < t := by
      refine Nat.pos_of_ne_zero fun e => data.activeY ?_
      have R := (reduced_of_changed h data.vX data.vY Changed.refl).1
      rw [e, R.rowY]
    have one : (1 : ZMod L) = 0 := prof.least 1 fun y => by rw [c]; rfl
    have : L = 1 := by
      have := (ZMod.natCast_eq_zero_iff 1 L).1 (by rwa [Nat.cast_one])
      exact Nat.dvd_one.1 this
    have := St.t_lt
    omega
  · have z := prof.blank i i1 ie
    have := odd (-(i : ZMod L))
    rw [neg_neg, z, neg_zero] at this
    exact ⟨z, this⟩
  · have old : ¬L ∣ n - j := fun d => by
      have := Nat.dvd_sub Ln d
      rw [Nat.sub_sub_self jn.le] at this
      exact pj this
    rw [← prof.value j j0 jn (Or.inl old)]
    obtain ⟨-, -, dY⟩ := reduced_of_changed h data.vX data.vY pre.1
    have := data.nN
    rw [diagList, diagList, ite_eq_left jn.le, ite_eq_left jn.le,
      dY j (n - j) (by omega) (by omega) (by omega)]

/-! ## A vanished lift average -/

/-- **The vanished average**: if the leading cycle vanishes off the multiples of the period `q` of
the component, then `q ∣ q₀`, so `D_X < q₀`. -/
theorem lt_small_stop (S : StopSetting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {q : ℕ} (qd : q ∣ L) (qH : q ∣ n - m) (Dq : D < q)
    (van : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y → C y = 0) : D < q₀ := by
  have data := S.entry
  have mn := S.lt
  have qn : q ∣ n := by
    have := dvd_add (qd.trans St.profile.dvd_m) qH
    rwa [Nat.add_sub_cancel' mn.le] at this
  have : (q₀ : ℤ) ∈ AddSubgroup.zmultiples (q : ℤ) := by
    have le : AddSubgroup.closure (support (intList (diagList (ent h.turn.xM) n)))
        ≤ AddSubgroup.zmultiples (q : ℤ) := by
      rw [AddSubgroup.closure_le]
      intro z hz
      rw [mem_support, intList] at hz
      split_ifs at hz with z0
      swap
      · exact absurd rfl hz
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = j := ⟨z.toNat, by omega⟩
      rw [Int.toNat_natCast] at hz
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
      by_contra qj
      have jn : j < n := by
        refine lt_of_le_of_ne (not_lt.1 fun c => hz (ite_eq_right (by omega)))
          fun e => qj (e ▸ qn)
      have j0 : 0 < j := Nat.pos_of_ne_zero fun e => qj (e ▸ dvd_zero q)
      have old : ¬L ∣ n - j := fun d => by
        have := Nat.dvd_sub qn (qd.trans d)
        rw [Nat.sub_sub_self jn.le] at this
        exact qj this
      have nq : ¬(q : ZMod L) ∣ (j : ZMod L) := fun d => by
        have := map_dvd (ZMod.castHom qd (ZMod q)) d
        rw [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
          ZMod.natCast_eq_zero_iff] at this
        exact qj this
      obtain ⟨-, -, dY⟩ := reduced_of_changed h data.vX data.vY pre.1
      have := data.nN
      have e : diagList Y n j = diagList (ent h.turn.xM) n j := by
        rw [diagList, diagList, ite_eq_left jn.le, ite_eq_left jn.le,
          dY j (n - j) (by omega) (by omega) (by omega)]
      exact hz (by rw [← e, St.profile.value j j0 jn (Or.inl old), van _ nq])
    refine le ?_
    rw [data.gcdY]
    exact AddSubgroup.mem_zmultiples _
  rw [Int.mem_zmultiples_iff, Int.natCast_dvd_natCast] at this
  have q₀0 : 0 < q₀ := Nat.pos_of_ne_zero fun e => by
    have := St.q₀_dvd
    rw [e, zero_dvd_iff] at this
    exact NeZero.ne L this
  exact lt_of_lt_of_le Dq (Nat.le_of_dvd q₀0 this)

/-- The vanished-average alternative in the general two-box setting. -/
theorem lt_small (S : Setting h m n Q t D q₀ p l W) {X Y : ℕ → ℕ → HField}
    (pre : Prepared h m Q p X Y) {L : ℕ} [NeZero L] {C : ZMod L → HField}
    (St : Stage N m n t q₀ l L X Y C) {q : ℕ} (qd : q ∣ L) (qH : q ∣ n - m) (Dq : D < q)
    (van : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y → C y = 0) : D < q₀ :=
  lt_small_stop S.stopSetting pre St qd qH Dq van

/-! ## The induction -/

/-- **`prop:two-boxes` from the three steps.** -/
theorem twoBoxes_of (G : GridStepStatement) (E : CentreStatement) (T : LargerBoxStatement) :
    TwoBoxesStatement := by
  intro N FM EB F B pair h m n Q t D q₀ mn nN lose data p l W LD
  have S : Setting h m n Q t D q₀ p l W := ⟨FM, EB, pair, lose, data, mn, nN, LD⟩
  obtain ⟨X, Y, pre⟩ := exists_prepared S
  have : NeZero l := ⟨LD.l_pos.ne'⟩
  have main : ∀ (L : ℕ) [NeZero L] (C : ZMod L → HField), Stage N m n t q₀ l L X Y C →
      Conclusion h m n l D q₀ := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L IH =>
      intro _ C St
      by_cases small : D < q₀
      · exact Or.inl small
      have R := (reduced_of_changed h data.vX data.vY pre.1).1
      have grid : ∀ s, 1 ≤ s → s ≤ n - m + 1 → Grid N L (m + s) X ∨ Conclusion h m n l D q₀ := by
        intro s s1
        induction s, s1 using Nat.le_induction with
        | base => exact fun _ => Or.inl (grid_one R St.profile)
        | succ s s1 ih =>
          intro sn
          rcases ih (by omega) with gs | done
          swap
          · exact Or.inr done
          by_cases off : ∃ u v, u + v = m + s ∧ ¬L ∣ u ∧ ¬L ∣ v ∧ X u v ≠ 0
          swap
          · push Not at off
            exact Or.inl (G F B N m n Q t D q₀ p l W h S X Y pre L C St s s1 (by omega) gs off)
          refine Or.inr ?_
          obtain ⟨u, v, uv, hu, hv, ne⟩ := off
          obtain ⟨q, q1, qL, qd, qH, δq, Dq, avg, next, -⟩ :=
            two_box_first_failure pair.not_same data mn pre.1 St.profile s1 (by omega) gs uv hu
              hv ne
          by_cases van : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y → C y = 0
          · exact Or.inl (lt_small S pre St qd qH Dq van)
          push Not at van
          by_cases sc : s < n - m
          · have av : liftSum q C ≠ 0 := by
              intro e
              obtain ⟨y, hy, Cy⟩ := van
              have z : ∑ j ∈ range (L / q), C (y - j * q) = 0 := by
                have r : ∑ j ∈ range (L / q), C (y - j * q)
                    = liftSum q C (y - ((L / q - 1 : ℕ) : ZMod L) * q) := by
                  rw [← sum_range_reflect]
                  refine sum_congr rfl fun j hj => ?_
                  rw [mem_range] at hj
                  congr 1
                  rw [Nat.cast_sub (show j ≤ L / q - 1 by omega)]
                  ring
                rw [r, e]
                rfl
              rw [← avg y hy] at z
              refine Cy ((mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 ?_))
              have := Nat.div_pos qL.le (by omega : 0 < q)
              omega
            obtain ⟨P, P3, Pq, Pdq, -, per⟩ := next (by omega) av
            obtain ⟨_, C', St'⟩ := restart S pre St qL qd qH avg van P3 Pq Pdq per
            exact IH P (by omega) C' St'
          · have sm : s = n - m := by omega
            have en : m + s = n := by omega
            rcases E F B N m n Q t D q₀ p l W h S X Y pre L C St (en ▸ gs)
              ⟨u, v, by omega, hu, hv, ne⟩ with c | ⟨P, _, C', PL, St'⟩
            · exact Or.inl c
            · exact IH P PL C' St'
      rcases grid (n - m + 1) (by omega) le_rfl with g | done
      swap
      · exact done
      rw [show m + (n - m + 1) = n + 1 by omega] at g
      rcases nN.lt_or_eq with c | c
      · exact T F B N m n Q t D q₀ p l W h S c X Y pre L C St g
      · exact conclude S pre St (c ▸ g)
  obtain ⟨prof, q0l, -, -, tl⟩ := two_box_profile data mn LD pre.1
  exact main l _ ⟨prof, dvd_rfl, q0l, tl, fun c => absurd c (lt_irrefl _)⟩

end SkewExistenceAyb.Boxes
