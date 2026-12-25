/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal.Opening

/-!
# The alternating signal statement from the odd rows

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`.  `AlternatingSignalStatement`
follows from `OddRowsStatement`: every odd proper row `t > Q` of `[X]` has zero strict part and
diagonal `ε`.  The rows below `Q` have this shape, hence `ε = ±1`, and no odd date of the order
with diagonal one is a simultaneous opening.  Conversely the statement implies
`OddRowsStatement`, so the two are equivalent.  `OddRowsStatement` is not proved here.
-/

namespace SkewExistenceAyb.Signal

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Induction SkewExistenceAyb.Layers
open PowerSeries (coeff X)

variable {N : ℕ}

/-! ## The common changes of variable -/

private theorem term_one (θ : HField) {r : ℕ} (hr : 1 ≤ r) (i j : ℕ) (M : ℕ → ℕ → HField) :
    powC (shift θ r) i i * powC (shift θ r) j j * M i j = M i j := by
  rw [powC_self (constantCoeff_shift θ r) (coeff_one_shift θ hr),
    powC_self (constantCoeff_shift θ r) (coeff_one_shift θ hr), one_mul, one_mul]

/-- A substitution keeps the entry at a corner below which the matrix vanishes. -/
private theorem subst_eq_corner (θ : HField) {r : ℕ} (hr : 1 ≤ r) (M : ℕ → ℕ → HField)
    (i j : ℕ) (z : ∀ p ≤ i, ∀ q ≤ j, ¬(p = i ∧ q = j) → M p q = 0) :
    substXY (shift θ r) M i j = M i j := by
  unfold substXY
  rw [sum_eq_single i, sum_eq_single j, term_one θ hr]
  · intro q hq qj
    have := mem_range.mp hq
    rw [z i le_rfl q (by omega) fun c => qj c.2, mul_zero]
  · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self j)) c
  · intro p hp pi
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.mp hp
    have := mem_range.mp hq
    rw [z p (by omega) q (by omega) fun c => pi c.1, mul_zero]
  · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self i)) c

/-- A substitution keeps a box supported at its corner. -/
private theorem subst_box (θ : HField) {r : ℕ} (hr : 1 ≤ r) (M : ℕ → ℕ → HField) {a b : ℕ}
    {v : HField} (box : ∀ p ≤ a, ∀ q ≤ b, M p q = if p = a ∧ q = b then v else 0) :
    ∀ p ≤ a, ∀ q ≤ b, substXY (shift θ r) M p q = if p = a ∧ q = b then v else 0 := by
  intro p hp q hq
  rw [subst_eq_corner θ hr, box p hp q hq]
  intro p' hp' q' hq' ne
  rw [box p' (by omega) q' (by omega), ite_eq_right]
  intro c
  exact ne ⟨by omega, by omega⟩

theorem changed_box {X Y X' Y' : ℕ → ℕ → HField} (c : Changed X Y X' Y') {a b : ℕ} {v : HField}
    (box : ∀ p ≤ a, ∀ q ≤ b, X p q = if p = a ∧ q = b then v else 0) :
    ∀ p ≤ a, ∀ q ≤ b, X' p q = if p = a ∧ q = b then v else 0 := by
  induction c with
  | refl => exact box
  | step θ r hr _ ih => exact subst_box θ hr _ ih

/-- Below the first total a substitution changes nothing, and it keeps the entries of that
total. -/
theorem changed_low {X Y X' Y' : ℕ → ℕ → HField} (c : Changed X Y X' Y') {m : ℕ}
    (low : ∀ i j, i ≤ N → j ≤ N → i + j < m → X i j = 0) :
    ∀ i j, i ≤ N → j ≤ N → i + j ≤ m → X' i j = X i j := by
  induction c with
  | refl => exact fun _ _ _ _ _ => rfl
  | step θ r hr _ ih =>
    intro i j hi hj hij
    rw [subst_eq_corner θ hr, ih i j hi hj hij]
    intro p hp q hq ne
    rw [ih p q (by omega) (by omega) (by omega)]
    exact low p q (by omega) (by omega) (by omega)

/-- **Triangular inversion.**  If the rows through `t` of the changed matrix have zero strict
part, so do those of the original one, and the two agree through the diagonal. -/
theorem changed_rows {X Y X' Y' : ℕ → ℕ → HField} (c : Changed X Y X' Y') {t : ℕ}
    (strict : ∀ i ≤ t, ∀ j, i + j < N → X' i j = 0) :
    (∀ i ≤ t, ∀ j, i + j < N → X i j = 0) ∧ ∀ i ≤ t, ∀ j, i + j ≤ N → X' i j = X i j := by
  induction c with
  | refl => exact ⟨strict, fun _ _ _ _ => rfl⟩
  | @step X₁ Y₁ θ r hr _ ih =>
    have key : ∀ n, ∀ i j, i + j = n → i ≤ t → n ≤ N →
        substXY (shift θ r) X₁ i j = X₁ i j ∧ (n < N → X₁ i j = 0) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro i j e it nN
        have eq : substXY (shift θ r) X₁ i j = X₁ i j := by
          refine subst_eq_corner θ hr _ i j fun p hp q hq ne => ?_
          have lt : p + q < n := by omega
          exact (ihn _ lt p q rfl (by omega) (by omega)).2 (by omega)
        exact ⟨eq, fun nN' => eq ▸ strict i it j (by omega)⟩
    have s₁ : ∀ i ≤ t, ∀ j, i + j < N → X₁ i j = 0 := fun i it j h =>
      (key _ i j rfl it h.le).2 h
    obtain ⟨a, b⟩ := ih s₁
    refine ⟨a, fun i it j h => ?_⟩
    rw [(key _ i j rfl it h).1, b i it j h]

/-! ## The rows below `Q` -/

/-- Rows below `Q`: zero strict part and the alternating diagonal. -/
theorem low_rows {F B : Diagram} {h : Coequal F B N} {m n Q t D q₀ : ℕ} (mN : m < N)
    (data : Entry h m n Q t D q₀) {X' Y' : ℕ → ℕ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y') {ε : HField}
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < N → X' i j = 0)
    (slice : ∀ u v : ℕ, 0 < u → u < N → u + v = N → X' u v = (-1) ^ (u + 1) * ε)
    {s : ℕ} (s0 : 0 < s) (sQ : s < Q) :
    ∀ b ≤ N - s, ent h.xM s b = if b = N - s then (-1) ^ (s + 1) * ε else 0 := by
  have Qm : 2 * Q + 1 ≤ m := data.double
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => data.vX i j hi hj c
  have keep := changed_low ch vX
  have zero : ∀ i ≤ s, ∀ j, i + j < N → X' i j = 0 := by
    intro i hi j hij
    rcases lt_trichotomy (i + j) m with c | c | c
    · rw [keep i j (by omega) (by omega) c.le]
      exact vX i j (by omega) (by omega) c
    · rw [keep i j (by omega) (by omega) c.le, show j = m - i by omega]
      exact data.minX i (by omega)
    · exact low i (by omega) j (by omega) c hij
  obtain ⟨orig, agree⟩ := changed_rows ch zero
  intro b hb
  split_ifs with c
  · rw [← agree s le_rfl b (by omega), slice s b s0 (by omega) (by omega)]
  · exact orig s le_rfl b (by omega)

/-! ## The odd rows -/

/-- `subsec:alternating`, the odd proper rows above `Q`: zero strict part and diagonal `ε`.  Not
proved here. -/
def OddRowsStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t 1 q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ ε : HField, ε ≠ 0 → Even m → Odd (N - m) → Even Q → 2 ∣ q₀ →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < N → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < N → u + v = N → X' u v = (-1) ^ (u + 1) * ε) →
        ∀ s, Odd s → Q < s → s < N →
          ∀ b ≤ N - s, ent h.xM s b = if b = N - s then ε else 0

/-- **The diagonal of row one is `±1`.** -/
private theorem sign_of_row_one {F B : Diagram} (h : Coequal F B N) (N2 : 2 ≤ N) {ε : HField}
    (ε0 : ε ≠ 0) (one : ∀ b ≤ N - 1, ent h.xM 1 b = if b = N - 1 then ε else 0)
    (box : ∀ {l : ℕ} {I I' : Diagram}, ItemOf F 1 l I → ItemOf B 1 l I' → 0 < l →
      ∀ (hI : IsConnectedSkew I) (hI' : IsConnectedSkew I'), chi hI' = chi hI → False) :
    ε = 1 ∨ ε = -1 := by
  have N1 : 1 ≤ N := by omega
  have t1F : 1 < span F := h.span_left.symm ▸ N2
  have t1B : 1 < span B := h.span_right.symm ▸ N2
  have d := dh_row_one h N1 one
  -- a positive item opened at `1`: the slope of the input in its last letter
  have item : ∀ {A D : Diagram} (hA : IsConnectedSkew A) {a l : ℕ}, ItemOf A a l D → 0 < l →
      a ≤ 1 → 1 ≤ a + l → a = 1 ∧ ∃ (J : ℕ+) (hD : IsConnectedSkew D),
        (J : ℕ) = 1 + l ∧ dh J (uA hA 1) = -(1 / chi hD) ∧
          ∀ b : ℕ+, 1 + l < (b : ℕ) → dh b (uA hA 1) = 0 := by
    intro A D hA a l hI l0 a1 _
    have a1' : a = 1 := le_antisymm a1 hI.one_le
    subst a1'
    set J : ℕ+ := ⟨1 + l, by omega⟩ with hJ
    refine ⟨rfl, J, hI.connected, rfl, ?_, fun b hb => ?_⟩
    · have s := slope_uA_item hA hI J rfl (r := 0) (Nat.zero_le _)
      rwa [Nat.add_zero, uA_zero] at s
    · exact high_uA_item hA hI (by omega) (b := b) (by omega)
  have cz : ∀ J : ℕ+, (J : ℕ) ≠ 1 → dh J (uA h.right 1) = dh J (uA h.left 1) := by
    intro J hJ
    have := d J
    rwa [dh_sub, ite_eq_right hJ, sub_eq_zero] at this
  have ne : ∀ {D : Diagram} (hD : IsConnectedSkew D), -(1 / chi hD) ≠ 0 := fun hD =>
    neg_ne_zero.mpr (one_div_ne_zero (chi_ne_zero hD))
  set T : ℕ+ := 1 with hT
  have single : ∀ {A : Diagram} (hA : IsConnectedSkew A), 1 < span A → IsCut A (1 - 1) →
      IsCut A 1 → (dh T (uA hA 1) = 0 ∨ dh T (uA hA 1) = -1) ∧
        ∀ b : ℕ+, 1 < (b : ℕ) → dh b (uA hA 1) = 0 := by
    intro A hA tA c1 c2
    have s := singleton_slopes hA le_rfl tA c1 c2 T rfl
    refine ⟨?_, fun b hb => (s.2.2 b hb).1⟩
    by_cases z : uA hA 1 = 0
    · exact Or.inl (by rw [z, dh_zero])
    · exact Or.inr (s.2.1 z).2
  rcases owner h.left le_rfl t1F with ⟨cF, cF'⟩ | ⟨a, l, I, hI, l0, a1, a2⟩ <;>
    rcases owner h.right le_rfl t1B with ⟨cB, cB'⟩ | ⟨a', l', I', hI', l0', a1', a2'⟩
  · have sF := (single h.left t1F cF cF').1
    have sB := (single h.right t1B cB cB').1
    have e := d T
    rw [dh_sub, ite_eq_left (show (T : ℕ) = 1 from rfl)] at e
    rcases sF with x | x <;> rcases sB with y | y <;> rw [x, y] at e
    · exact absurd (by rw [← e, sub_zero]) ε0
    · exact Or.inr (by rw [← e, sub_zero])
    · exact Or.inl (by rw [← e, zero_sub, neg_neg])
    · exact absurd (by rw [← e, sub_self]) ε0
  · obtain ⟨-, J, hD, Jv, slope, -⟩ := item h.right hI' l0' a1' a2'
    have J1 : 1 < (J : ℕ) := by omega
    rw [cz J J1.ne', (single h.left t1F cF cF').2 J J1] at slope
    exact absurd slope.symm (ne hD)
  · obtain ⟨-, J, hD, Jv, slope, -⟩ := item h.left hI l0 a1 a2
    have J1 : 1 < (J : ℕ) := by omega
    rw [← cz J J1.ne', (single h.right t1B cB cB').2 J J1] at slope
    exact absurd slope.symm (ne hD)
  · obtain ⟨rfl, J, hD, Jv, slope, high⟩ := item h.left hI l0 a1 a2
    obtain ⟨rfl, J', hD', Jv', slope', high'⟩ := item h.right hI' l0' a1' a2'
    have le1 : l ≤ l' := by
      by_contra c
      have z := high' J (by omega)
      rw [cz J (by omega), slope] at z
      exact ne hD z
    have le2 : l' ≤ l := by
      by_contra c
      have z := high J' (by omega)
      rw [← cz J' (by omega), slope'] at z
      exact ne hD' z
    obtain rfl : l = l' := le_antisymm le1 le2
    obtain rfl : J = J' := PNat.coe_injective (Jv.trans Jv'.symm)
    have e := slope'.symm.trans ((cz J (by omega)).trans slope)
    rw [neg_inj, one_div, one_div, inv_inj] at e
    exact (box hI hI' l0 hD hD' e).elim

/-- **`AlternatingSignalStatement` from the odd rows.** -/
theorem alternatingSignal_of_oddRows (hR : OddRowsStatement) : AlternatingSignalStatement := by
  intro N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice
  have Qm : 2 * Q + 1 ≤ m := data.double
  have Q0 : Q ≠ 0 := by
    intro c
    apply data.activeX
    rw [c]
    unfold ent
    split_ifs
    exacts [h.xM_zero_row _, rfl]
  have Q2 : 2 ≤ Q := by obtain ⟨k, hk⟩ := Qe; omega
  have N2 : 2 ≤ N := by omega
  have neg_odd : ∀ s : ℕ, Odd s → (-1 : HField) ^ (s + 1) = 1 := fun s os =>
    (os.add_odd odd_one).neg_one_pow
  have rows : ∀ s, Odd s → s < N →
      ∀ b ≤ N - s, ent h.xM s b = if b = N - s then ε else 0 := by
    intro s os sN b hb
    rcases lt_trichotomy s Q with c | c | c
    · have := low_rows mN data ch low slice os.pos c b hb
      rwa [neg_odd s os, one_mul] at this
    · exact absurd (c ▸ Qe) (Nat.not_even_iff_odd.mpr os)
    · exact hR N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice
        s os c sN b hb
  have one := rows 1 odd_one (by omega)
  -- no odd simultaneous opening, on either order
  have noOpen : ∀ (s : ℕ), Odd s → s < N → ∀ (l : ℕ) (I I' : Diagram), ItemOf F s l I →
      ItemOf B s l I' → 0 < l → ∀ (hI : IsConnectedSkew I) (hI' : IsConnectedSkew I'),
        chi hI' = chi hI → False := by
    intro s os sN l I I' hI hI' l0 cI cI' monic
    have box := opening_box h hI hI' l0 monic ε0 one (rows s os sN)
    have sl : s + l < N := h.span_left ▸ hI.lt_span
    have changed := changed_box ch box (s + 1) le_rfl (N - s - 1) le_rfl
    rw [ite_eq_left ⟨rfl, rfl⟩, slice (s + 1) (N - s - 1) (by omega) (by omega) (by omega),
      show s + 1 + 1 = s + 2 by omega, (os.add_even even_two).neg_one_pow] at changed
    have : (2 : HField) * ε = 0 := by linear_combination -changed
    exact mul_ne_zero two_ne_zero ε0 this
  have sign := sign_of_row_one h N2 ε0 one fun hI hI' l0 cI cI' e =>
    noOpen 1 odd_one (by omega) _ _ _ hI hI' l0 cI cI' e
  -- the good order
  have good : ∀ {F' B' : Diagram} (h' : Coequal F' B' N),
      (∀ s, Odd s → s < N → ∀ b ≤ N - s, ent h'.xM s b = if b = N - s then 1 else 0) →
      (∀ (s : ℕ), Odd s → s < N → ∀ (l : ℕ) (I I' : Diagram) (hI : ItemOf F' s l I)
        (hI' : ItemOf B' s l I'), 0 < l → chi hI'.connected = chi hI.connected → False) →
      ∀ s < N, Odd s → vA h'.left s = 0 ∧ uA h'.right s = 0 := by
    intro F' B' h' r no s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro sN os
      by_contra c
      have bad : vA h'.left s ≠ 0 ∨ uA h'.right s ≠ 0 := by
        by_contra q
        push Not at q
        exact c q
      have row := r s os sN
      obtain ⟨l, I, I', hI, hI', l0, monic⟩ := first_bad_opening h' os sN
        (fun s' lt o => ih s' lt (lt.trans sN) o) bad
        (fun j hj jN => by rw [row (N - j) (by omega), ite_eq_right (by omega)])
        (by rw [row (N - s) le_rfl, ite_eq_left rfl])
      exact no s os sN l I I' hI hI' l0 monic
  rcases sign with e | e
  · refine Or.inl (good h (fun s os sN b hb => by rw [rows s os sN b hb, e]) ?_)
    intro s os sN l I I' hI hI' l0 monic
    exact noOpen s os sN l I I' hI hI' l0 _ _ monic
  · refine Or.inr (good h.swap (fun s os sN b hb => ?_) ?_)
    · rw [h.ent_swap, rows s os sN b hb, e]
      split_ifs
      · rw [neg_neg]
      · rw [neg_zero]
    · intro s os sN l I I' hI hI' l0 monic
      exact noOpen s os sN l I' I hI' hI l0 _ _ monic.symm

/-! ## The converse -/

/-- **The good dates give the odd rows**: if `V_F` and `U_B` vanish at the odd dates through `s`,
row `s` of `[X]` has zero strict part and diagonal one. -/
theorem row_of_good {F B : Diagram} (h : Coequal F B N) {s : ℕ} (os : Odd s) (sN : s < N)
    (good : ∀ r ≤ s, Odd r → vA h.left r = 0 ∧ uA h.right r = 0) :
    ∀ b ≤ N - s, ent h.xM s b = if b = N - s then 1 else 0 := by
  have s0 : 0 < s := os.pos
  have F0 : PowerSeries.constantCoeff (uS h.left) ≠ 0 := constantCoeff_uS _
  have H0 : PowerSeries.constantCoeff (hS : PowerSeries HField) ≠ 0 := by
    rw [hS, PowerSeries.constantCoeff_mk]
    simp [hK]
  have bad := first_bad_log h.left h.right os fun r lt o => good r lt.le o
  have split : PowerSeries.derivative (hS * uS h.left) * (hS * uS h.left)⁻¹
      = PowerSeries.derivative hS * hS⁻¹
        + PowerSeries.derivative (uS h.left) * (uS h.left)⁻¹ := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev]
    have a := PowerSeries.mul_inv_cancel _ F0
    have b := PowerSeries.mul_inv_cancel _ H0
    linear_combination (PowerSeries.derivative (uS h.left) * (uS h.left)⁻¹) * b
      + (PowerSeries.derivative hS * hS⁻¹) * a
  have shift : ∀ f : PowerSeries HField, coeff (s - 1) f = coeff s (X * f) := fun f => by
    obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, PowerSeries.coeff_succ_X_mul]
  rw [split, sub_add_eq_sub_sub, sub_right_comm, shift, mul_sub, mul_sub, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, map_sub, map_sub] at bad
  change coeff s (zlog h.right) - coeff s (zlog h.left)
    - coeff s (X * PowerSeries.derivative hS * hS⁻¹) = s * (uA h.right s - vA h.left s) at bad
  rw [(good s le_rfl os).1, (good s le_rfl os).2, sub_self, mul_zero, sub_eq_zero] at bad
  have s' : (s : HField) ≠ 0 := Nat.cast_ne_zero.mpr s0.ne'
  set c := coeff s (X * PowerSeries.derivative hS * hS⁻¹) / (s : HField) with hc
  have e : coeff s (zlog h.right) - coeff s (zlog h.left) = s * c := by
    rw [bad, hc, mul_div_cancel₀ _ s']
  refine row_of_dh h sN.le s0 e fun a ha _ => ?_
  have nat : dh a (s : HField) = 0 := by simpa using dh_algebraMap a (s : Lambda)
  have d := congrArg (dh a) (show (s : HField) * c
    = coeff s (X * PowerSeries.derivative hS * hS⁻¹) by rw [hc, mul_div_cancel₀ _ s'])
  rw [dh_mul, nat, zero_mul, zero_add, dh_coeff_logH s a ha] at d
  refine mul_left_cancel₀ s' (d.trans ?_)
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]

/-- The row description is what the signal statement asserts: on an order whose odd dates are all
good, every odd proper row has zero strict part and diagonal one. -/
theorem rows_of_signal {F B : Diagram} (h : Coequal F B N)
    (good : ∀ s < N, Odd s → vA h.left s = 0 ∧ uA h.right s = 0) :
    ∀ s, Odd s → s < N → ∀ b ≤ N - s, ent h.xM s b = if b = N - s then 1 else 0 :=
  fun _ os sN => row_of_good h os sN fun r le o => good r (le.trans_lt sN) o

/-- **The odd rows are no stronger than the signal statement.** -/
theorem oddRows_of_alternatingSignal (hs : AlternatingSignalStatement) : OddRowsStatement := by
  intro N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice
    s os Qs sN
  have Qm : 2 * Q + 1 ≤ m := data.double
  have Q0 : Q ≠ 0 := by
    intro c
    apply data.activeX
    rw [c]
    unfold ent
    split_ifs
    exacts [h.xM_zero_row _, rfl]
  have Q2 : 2 ≤ Q := by obtain ⟨k, hk⟩ := Qe; omega
  have one := low_rows mN data ch low slice one_pos (show 1 < Q by omega)
  rw [show (-1 : HField) ^ (1 + 1) = 1 by ring, one_mul] at one
  have at1 := one (N - 1) le_rfl
  rw [ite_eq_left rfl] at at1
  rcases hs N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice
    with g | g
  · have r := rows_of_signal h g
    have e := r 1 odd_one (by omega) (N - 1) le_rfl
    rw [at1, ite_eq_left rfl] at e
    intro b hb
    rw [r s os sN b hb, e]
  · have r := rows_of_signal h.swap g
    have e := r 1 odd_one (by omega) (N - 1) le_rfl
    rw [h.ent_swap, at1, ite_eq_left rfl] at e
    intro b hb
    have v := r s os sN b hb
    rw [h.ent_swap, neg_eq_iff_eq_neg] at v
    rw [v, show ε = -1 by rw [← e, neg_neg]]
    split_ifs
    · rfl
    · rw [neg_zero]

end SkewExistenceAyb.Signal
