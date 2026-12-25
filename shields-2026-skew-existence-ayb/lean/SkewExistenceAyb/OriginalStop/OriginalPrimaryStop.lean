/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.PulseStopSimultaneous

/-!
# The original positive-primary stop

Both cost cases use the same selected completion and its actual least-period cycle.
The simultaneous entries remain the original ones.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers PowerSeries

/-- The descended cycle is the completion at every residue, not merely a
cycle sharing a period with it. -/
theorem selected_completion_reads {L n a k : ℕ} [NeZero L] [NeZero k]
    (T : Strip HField L) (TA : T.A = n) (Tσ : T.σ = a) (a0 : 0 < a)
    (kd : k ∣ L) (P : ZMod k → HField)
    (lift : ∀ s : ℤ, -(a : ℤ) < s → s < n → T.lift s = P s) :
    ∀ z : ZMod L, T.F z = P (ZMod.castHom kd (ZMod k) z) := by
  intro z
  have zn : (z.val : ℤ) < n := by
    have h := T.bounds
    have zL := ZMod.val_lt z
    rw [TA] at h
    omega
  have h := lift (z.val : ℤ) (by omega) zn
  unfold Strip.lift at h
  rw [ite_eq_left (by rw [Tσ, TA]; omega), Int.cast_natCast, ZMod.natCast_zmod_val] at h
  have arg : ZMod.castHom kd (ZMod k) z = (z.val : ZMod k) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  rw [arg]
  simpa only [Int.cast_natCast] using h

/-- The selected `k` is exactly the least natural period of the actual
completion, including on its exceptional residues. -/
theorem selected_completion_exact_period {L k : ℕ} [NeZero L] [NeZero k]
    (T : Strip HField L) (kd : k ∣ L) (P : ZMod k → HField)
    (readF : ∀ z : ZMod L, T.F z = P (ZMod.castHom kd (ZMod k) z))
    (least : ∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) :
    (∀ z : ZMod L, T.F (z + k) = T.F z) ∧
    (∀ t : ℕ, (∀ z : ZMod L, T.F (z + t) = T.F z) → k ∣ t) := by
  constructor
  · intro z
    rw [readF, readF z, map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro t per
    have zp : (t : ZMod k) = 0 := least (t : ZMod k) (by
      intro x
      obtain ⟨s, rfl⟩ := ZMod.intCast_surjective x
      have h := per (s : ZMod L)
      rw [readF, readF (s : ZMod L), map_add, map_intCast, map_natCast] at h
      exact h)
    exact (ZMod.natCast_eq_zero_iff t k).1 zp

/-- The two geometric blanks are literal zeros, independently of any period. -/
theorem true_pulse_blanks {X : ℕ → ℕ → HField} {n a w : ℕ} {y : ℤ}
    (left : y + a + w < 0 ∨ n < y) : tabZ X n a w y = 0 := by
  unfold tabZ zent
  rw [ite_eq_right (by omega)]

/-- The trial divisor of a stop stage divides the true pulse base total. -/
theorem stop_divisor_dvd_total {X Y : ℕ → ℕ → HField}
    {n e a H Q R q ℓ N h j₀ : ℕ} {c : ZMod ℓ → HField}
    (D : StopData X Y n e a H Q R q ℓ N h j₀ c) : q ∣ n := by
  have hm : q ∣ n - H := (dvd_mul_right q (ℓ * N)).trans D.p_m
  have hH : q ∣ H := D.H_eq ▸ dvd_mul_right q h
  have sum := dvd_add hm hH
  simpa only [Nat.sub_add_cancel D.H_le] using sum

/-- Complementary coordinates test divisibility of the true first exponent
when the stop divisor divides `n`. -/
theorem complement_grid_iff {q n : ℕ} (qn : q ∣ n) (y : ℤ) :
    ((q : ℤ) ∣ (n : ℤ) - y) ↔ ((q : ℤ) ∣ y) := by
  have hn : (q : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.2 qn
  constructor
  · intro h
    have v := dvd_sub hn h
    simpa only [sub_sub_cancel] using v
  · intro h
    exact dvd_sub hn h

/-- Convert the period's omitted congruence to the actual two exponents. -/
theorem period_on_true_pairs {E n e a : ℕ} {f : ℕ → ℤ → HField} (En : E ∣ n)
    (per : ∀ w < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + w) →
      -(e : ℤ) ≤ y → y + E + a + w ≤ n + e → y ≠ n → y + E ≠ n →
      y + a + w ≠ 0 → y + E + a + w ≠ 0 → f w (y + E) = f w y) :
    ∀ w < E, ∀ y : ℤ, ¬((E : ℤ) ∣ (n : ℤ) - y ∧ (E : ℤ) ∣ y + a + w) →
      -(e : ℤ) ≤ y → y + E + a + w ≤ n + e → y ≠ n → y + E ≠ n →
      y + a + w ≠ 0 → y + E + a + w ≠ 0 → f w (y + E) = f w y := by
  intro w hw y nonsim lo hi yn yen ya yea
  exact per w hw y (fun h => nonsim ⟨(complement_grid_iff En y).2 h.1, h.2⟩)
    lo hi yn yen ya yea

/-- A grid below a stop survives any common substitution agreeing through
the stop's entire pre-primary window. -/
theorem stop_grid_transport {A B : ℕ → ℕ → HField} {n J R E : ℕ}
    (bound : J - 1 < R)
    (agree : ∀ i j, i + j ≤ n + R → B i j = A i j)
    (grid : ∀ r < J, ∀ i j, A i j ≠ 0 → i + j ≤ n + r → E ∣ i ∧ E ∣ j) :
    ∀ r < J, ∀ i j, B i j ≠ 0 → i + j ≤ n + r → E ∣ i ∧ E ∣ j := by
  intro r rJ i j ne fit
  have same := agree i j (by omega)
  exact grid r rJ i j (by rwa [same] at ne) fit

/-- The original-stop output, on the actual common variables. The period is
stated on the full fitting interval with both axes and simultaneous pairs omitted. -/
def OriginalStopPayload {F B : Diagram} (n e a H Q L p k q₀ : ℕ) (co : Coequal F B (n + e))
    (X Y X' Y' : ℕ → ℕ → HField) : Prop :=
  ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
    ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
    ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
    constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
    (∀ i j, X' i j = substXY φ (ent co.xM) i j) ∧
    (∀ i j, Y' i j = substXY φ (ent co.turn.xM) i j) ∧
    (∀ i j, i + j < n + a → substXY φ (ent co.xM) i j = X i j) ∧
    (∀ i j, i + j < n + (H + a) → substXY φ (ent co.turn.xM) i j = Y i j) ∧
    (∀ i j, i + j ≤ n + e → substXY φ (ent co.turn.xM) i j = Y i j) ∧
    BB = q₀ ∧
    countedDivisor (substXY φ (ent co.turn.xM)) n e BB (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
    U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e BB J ∧
    k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
    (∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j) ∧
    (∀ i j, i + j ≤ n + (H + a) →
      substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j) ∧
    (∀ i j, i + j < n + a → substXY ψ (ent co.xM) i j = X i j) ∧
    (∀ i j, i + j < n + (H + a) → substXY ψ (ent co.turn.xM) i j = Y i j) ∧
    StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q
      (J - 1) E ℓ' kk h' j₀ c' ∧
    E ∣ n ∧ (∀ y : ℤ, ((E : ℤ) ∣ (n : ℤ) - y) ↔ ((E : ℤ) ∣ y)) ∧
    (∀ r < J, ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
      E ∣ i ∧ E ∣ j) ∧
    (∀ r < J, ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
      E ∣ i ∧ E ∣ j) ∧
    (∀ w < E, ∀ y : ℤ, ¬((E : ℤ) ∣ (n : ℤ) - y ∧ (E : ℤ) ∣ y + a + w) → -(e : ℤ) ≤ y →
      y + E + a + w ≤ n + e → y ≠ n → y + E ≠ n → y + a + w ≠ 0 → y + E + a + w ≠ 0 →
      tabZ (substXY ψ (ent co.xM)) n a w (y + E) = tabZ (substXY ψ (ent co.xM)) n a w y) ∧
    (∀ w < E, ∀ y : ℤ, -(e : ℤ) ≤ y → y + a + w < 0 →
      tabZ (substXY ψ (ent co.xM)) n a w y = 0) ∧
    (∀ w < E, ∀ y : ℤ, n < y → y + a + w ≤ n + e →
      tabZ (substXY ψ (ent co.xM)) n a w y = 0)

/-- The same stop payload with the exact U₀/J choice on its own `φ` table. -/
def OriginalStopPayloadWithDates {F B : Diagram} (n e a H Q L p k q₀ : ℕ)
    (co : Coequal F B (n + e)) (X Y X' Y' : ℕ → ℕ → HField) : Prop :=
  ∃ ℓ kk : ℕ, L = k * ℓ ∧ p = k * (ℓ * kk) ∧
    ∃ φ : PowerSeries HField, ∃ BB K U₀ j₀ J E ℓ' h' : ℕ,
    ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
    constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
    (∀ i j, X' i j = substXY φ (ent co.xM) i j) ∧
    (∀ i j, Y' i j = substXY φ (ent co.turn.xM) i j) ∧
    (∀ i j, i + j < n + a → substXY φ (ent co.xM) i j = X i j) ∧
    (∀ i j, i + j < n + (H + a) → substXY φ (ent co.turn.xM) i j = Y i j) ∧
    (∀ i j, i + j ≤ n + e → substXY φ (ent co.turn.xM) i j = Y i j) ∧
    BB = q₀ ∧ ExactStopDates (substXY φ (ent co.turn.xM)) n e BB K U₀ J ∧
    countedDivisor (substXY φ (ent co.turn.xM)) n e BB (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
    U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e BB J ∧
    k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = k * ℓ ∧ H = E * h' ∧
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
    (∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j) ∧
    (∀ i j, i + j ≤ n + (H + a) →
      substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j) ∧
    (∀ i j, i + j < n + a → substXY ψ (ent co.xM) i j = X i j) ∧
    (∀ i j, i + j < n + (H + a) → substXY ψ (ent co.turn.xM) i j = Y i j) ∧
    StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q
      (J - 1) E ℓ' kk h' j₀ c' ∧
    E ∣ n ∧ (∀ y : ℤ, ((E : ℤ) ∣ (n : ℤ) - y) ↔ ((E : ℤ) ∣ y)) ∧
    (∀ r < J, ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
      E ∣ i ∧ E ∣ j) ∧
    (∀ r < J, ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
      E ∣ i ∧ E ∣ j) ∧
    (∀ w < E, ∀ y : ℤ, ¬((E : ℤ) ∣ (n : ℤ) - y ∧ (E : ℤ) ∣ y + a + w) → -(e : ℤ) ≤ y →
      y + E + a + w ≤ n + e → y ≠ n → y + E ≠ n → y + a + w ≠ 0 → y + E + a + w ≠ 0 →
      tabZ (substXY ψ (ent co.xM)) n a w (y + E) = tabZ (substXY ψ (ent co.xM)) n a w y) ∧
    (∀ w < E, ∀ y : ℤ, -(e : ℤ) ≤ y → y + a + w < 0 →
      tabZ (substXY ψ (ent co.xM)) n a w y = 0) ∧
    (∀ w < E, ∀ y : ℤ, n < y → y + a + w ≤ n + e →
      tabZ (substXY ψ (ent co.xM)) n a w y = 0)

/-- The date-bearing stop has the original stop payload with the same witnesses. -/
theorem OriginalStopPayloadWithDates.forget {F B : Diagram} {n e a H Q L p k q₀ : ℕ}
    {co : Coequal F B (n + e)} {X Y X' Y' : ℕ → ℕ → HField}
    (P : OriginalStopPayloadWithDates n e a H Q L p k q₀ co X Y X' Y') :
    OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y' := by
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ,
    φ0, φ1, ex, ey, oldX, oldY, visY, baseEq, _, tail⟩ := P
  exact ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ,
    φ0, φ1, ex, ey, oldX, oldY, visY, baseEq, tail⟩

/-- The actual strip agrees with its selected completion on every regular
proper pair; no value is assigned on either exceptional residue. -/
theorem actual_strip_regular {L n e a k : ℕ} [NeZero L] [NeZero k]
    {X : ℕ → ℕ → HField} (T : Strip HField L)
    (TA : T.A = n) (Tw : T.w = e) (Tσ : T.σ = a) (ae : a ≤ e)
    (Tx : T.x = fun s => if -(a : ℤ) < s ∧ s < n then
      X ((n : ℤ) - s).toNat (s + a).toNat else 0)
    (P : ZMod k → HField)
    (lift : ∀ s : ℤ, -(a : ℤ) < s → s < n → T.lift s = P s) :
    ∀ s : ℤ, 0 < s + a → s < n → ¬(L : ℤ) ∣ (n : ℤ) - s →
      ¬(L : ℤ) ∣ s + a → tabZ X n a 0 s = P s := by
  intro s s0 sn h1 h2
  have ne1 : (s : ZMod L) ≠ (T.A : ZMod L) := by
    rw [TA]
    intro h
    apply h1
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    simpa only [Int.cast_natCast] using h
  have ne2 : (s : ZMod L) ≠ -(T.σ : ZMod L) := by
    rw [Tσ]
    intro h
    apply h2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp only [Int.cast_natCast] at h
    rw [Int.cast_add, Int.cast_natCast, h, neg_add_cancel]
  have reg := T.x_eq_F s (by rw [Tw]; omega) (by rw [TA]; omega) ne1 ne2
  have val : T.x s = T.lift s := by
    rw [Strip.lift, ite_eq_left (by rw [Tσ, TA]; omega)]
    exact reg
  rw [Tx] at val
  dsimp only at val
  rw [ite_eq_left (by omega : -(a : ℤ) < s ∧ s < n)] at val
  unfold tabZ zent
  rw [ite_eq_left (by omega),
    show (s + (a : ℤ) + ((0 : ℕ) : ℤ)).toNat = (s + a).toNat by omega]
  exact val.trans (lift s (by omega) sn)

/-- One actual completion, one least-period cycle and one common pair serve
both branches. The simultaneous branch makes no new change at all. -/
theorem original_primary_selected {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.StopSetting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    {u v : ℕ} (uv : u + v = n + a) (ou : ¬L ∣ u) (ov : ¬L ∣ v) (ne : X u v ≠ 0) :
    ∃ (k : ℕ) (P : ZMod k → HField) (T : Strip HField L)
      (X' Y' : ℕ → ℕ → HField),
      1 < k ∧ k < L ∧ ∃ kd : k ∣ L,
      k ∣ n ∧ e < a + k ∧ T.A = n ∧ T.w = e ∧ T.σ = a ∧
      T.C = leadingSlice Y n ∧ T.B = C ∧
      T.x = (fun s => if -(a : ℤ) < s ∧ s < n then
        X ((n : ℤ) - s).toNat (s + a).toNat else 0) ∧
      T.F ≠ 0 ∧ (∀ z : ZMod L, T.F z = P (ZMod.castHom kd (ZMod k) z)) ∧
      (∀ z : ZMod L, T.F (z + k) = T.F z) ∧
      (∀ t : ℕ, (∀ z : ZMod L, T.F (z + t) = T.F z) → k ∣ t) ∧
      (∀ z, P (-(a : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(a : ℤ) - 1 → P s = 0) ∧
      (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - a → P s = 0) ∧
      Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + a → X' i j = X i j) ∧
      (∀ i j, i + j < n + (H + a) → Y' i j = Y i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ s : ℤ, 0 < s + a → s < n →
        ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X' n a 0 s = P s) ∧
      (L ∣ H + a → X' = X ∧ Y' = Y) ∧
      (¬L ∣ H + a → ∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s) := by
  obtain ⟨T, TA, Tw, Tσ, TC, Tx, TB⟩ := Boxes.actualStrip_stop S pre St (σ := a) (by omega) (by omega) grid
  have Tw' : T.w = e := by simpa using Tw
  have lead : T.C = leadingSlice Y n := by
    change T.C = (fun i : ℤ => if 0 < i ∧ i < n then diagList Y n i.toNat else 0)
    exact TC
  have nz := strip_nonzero_of_failure T TA Tw' Tσ ae Tx uv ou ov ne
  obtain ⟨k, P, k1, kL, kd, kn, small, odd, least, lift⟩ := completed_pulse_cycle T TA Tσ nz
  have : NeZero k := ⟨by omega⟩
  have e_lt : e < a + k := by rw [Tw', Tσ] at small; omega
  have readF := selected_completion_reads T TA Tσ a0 kd P lift
  have ⟨perF, leastF⟩ := selected_completion_exact_period T kd P readF least
  have ⟨negblank, posblank⟩ := completion_cycle_blanks T TA Tw' Tσ a0 kd P nz lift
  have regular := actual_strip_regular T TA Tw' Tσ ae Tx P lift
  by_cases cost : L ∣ H + a
  · have profile : ∀ s : ℤ, 0 < s + a → s < n →
        ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X n a 0 s = P s := by
      intro s s0 sn nonsim
      have same := simultaneous_excluded_iff Hm St.profile.dvd_m cost s
      exact regular s s0 sn (fun h => nonsim ⟨h, same.1 h⟩)
        (fun h => nonsim ⟨same.2 h, h⟩)
    exact ⟨k, P, T, X, Y, k1, kL, kd, kn, e_lt, TA, Tw', Tσ, lead, TB, Tx, nz, readF, perF, leastF, odd,
      least, negblank, posblank, pre.1, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, profile,
      fun _ => ⟨rfl, rfl⟩, fun h => False.elim (h cost)⟩
  · obtain ⟨X', Y', changed, agreeX, agreeYstrict, agreeY, _, full⟩ :=
      anchor_and_clear_strip_stop S Hm pre St a0 ae er cost grid
        (d := 1) (fun i j ne fit => ⟨one_dvd i, one_dvd j⟩) T TA Tw' Tσ lead Tx
    have profile : ∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s := by
      intro s s0 sn
      obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = n - s := ⟨((n : ℤ) - s).toNat, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = s + a := ⟨(s + a).toNat, by omega⟩
      have sum : i + j = n + a := by omega
      have eq := full i (by omega) j (by omega) sum
      rw [show ((n : ℤ) - i) = s by omega, lift s (by omega) sn] at eq
      unfold tabZ zent
      rw [ite_eq_left (by omega), show ((n : ℤ) - s).toNat = i by omega,
        show (s + (a : ℤ) + ((0 : ℕ) : ℤ)).toNat = j by omega]
      exact eq
    exact ⟨k, P, T, X', Y', k1, kL, kd, kn, e_lt, TA, Tw', Tσ, lead, TB, Tx, nz, readF, perF, leastF, odd,
      least, negblank, posblank, changed, agreeX, agreeYstrict, agreeY, fun s s0 sn _ => profile s s0 sn,
      fun h => False.elim (cost h), fun _ => profile⟩

/-- A genuine first failure of the old grid has an actual coefficient off
both axes. Mixed-only failures are ruled out by the two-box clearing. -/
theorem private_of_grid_failure {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (S : Boxes.StopSetting co m n Q t D q₀ p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (St : Boxes.Stage (n + e) m n t q₀ l L X Y C)
    (ae : a ≤ e) (grid : Boxes.Grid (n + e) L (n + a) X)
    (failure : ∃ i j, i + j = n + a ∧ X i j ≠ 0 ∧ (¬L ∣ i ∨ ¬L ∣ j)) :
    ∃ u v, u + v = n + a ∧ ¬L ∣ u ∧ ¬L ∣ v ∧ X u v ≠ 0 := by
  by_contra none
  have off : ∀ i j, i + j = m + (H + a) → ¬L ∣ i → ¬L ∣ j → X i j = 0 := by
    intro i j sum oi oj
    by_contra nz
    exact none ⟨i, j, by omega, oi, oj, nz⟩
  obtain ⟨R, diag, -⟩ := Boxes.reduced_of_changed co S.entry.vX S.entry.vY pre.1
  have basis := Boxes.basis_of_stop S pre.1 St
  have norm : ∀ w, 1 ≤ w → w ≤ H + a → ¬p ∣ w → X (m - Q) (Q + w) = 0 :=
    fun w w1 wr np => pre.2 w w1 np (by omega)
  have gr : Boxes.Grid (n + e) L (m + (H + a)) X := by
    rw [show m + (H + a) = n + a by omega]
    exact grid
  have clear := Boxes.clear_grade_stop S basis (R.localControl (H + a)) diag norm
    (by have := S.lt; omega) (by omega) gr off
  obtain ⟨i, j, sum, nz, bad⟩ := failure
  have ij := clear i j (by omega) (by omega) (by omega) nz
  exact bad.elim (fun h => h ij.1) (fun h => h ij.2)

/-- **`lem:original-stop`, original positive-primary scope.** One actual
completion selects the same `k` and the same profile in either cost case.
The only conditional inputs after selection are the case `k ≤ e` and the
paper's no-opposite-failure grid at that `k`. -/
theorem original_primary_stop_with_dates {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (pair : IsNonrotationPair F B) (data : Entry co m n Q t D q₀)
    (mn : m < n) (LD : LeadingData co m n p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (leading : Boxes.Profile (n + e) m n X Y L C)
    (L_l : L ∣ l) (qL : q₀ ∣ L) (tL : t < L)
    (reduced : L < l → L ∣ H)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (failure : ∃ i j, i + j = n + a ∧ X i j ≠ 0 ∧ (¬L ∣ i ∨ ¬L ∣ j)) :
    ∃ (k : ℕ) (P : ZMod k → HField) (T : Strip HField L)
      (X' Y' : ℕ → ℕ → HField),
      1 < k ∧ k < L ∧ ∃ kd : k ∣ L,
      k ∣ n ∧ e < a + k ∧ T.A = n ∧ T.w = e ∧ T.σ = a ∧
      T.C = leadingSlice Y n ∧ T.B = C ∧
      T.x = (fun s => if -(a : ℤ) < s ∧ s < n then
        X ((n : ℤ) - s).toNat (s + a).toNat else 0) ∧
      T.F ≠ 0 ∧ (∀ z : ZMod L, T.F z = P (ZMod.castHom kd (ZMod k) z)) ∧
      (∀ z : ZMod L, T.F (z + k) = T.F z) ∧
      (∀ t : ℕ, (∀ z : ZMod L, T.F (z + t) = T.F z) → k ∣ t) ∧
      (∀ z, P (-(a : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(a : ℤ) - 1 → P s = 0) ∧
      (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - a → P s = 0) ∧
      Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + a → X' i j = X i j) ∧
      (∀ i j, i + j < n + (H + a) → Y' i j = Y i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ s : ℤ, 0 < s + a → s < n →
        ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X' n a 0 s = P s) ∧
      (L ∣ H + a → X' = X ∧ Y' = Y) ∧
      (¬L ∣ H + a → ∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s) ∧
      (k ≤ e → (∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) →
        OriginalStopPayloadWithDates n e a H Q L p k q₀ co X Y X' Y') := by
  let S : Boxes.StopSetting co m n Q t D q₀ p l W := ⟨pair, data, mn, LD⟩
  let St : Boxes.Stage (n + e) m n t q₀ l L X Y C :=
    ⟨leading, L_l, qL, tL, fun h => by
      rw [show n - m = H by omega]
      exact reduced h⟩
  obtain ⟨u, v, uv, ou, ov, ne⟩ := private_of_grid_failure S Hm pre St ae grid failure
  obtain ⟨k, P, T, X', Y', k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, TB, Tx, nz, readF, perF, leastF, odd,
    least, negblank, posblank, changed, agreeX, agreeYstrict, agreeY, prof, sim, off⟩ :=
    original_primary_selected S Hm pre St a0 ae er grid uv ou ov ne
  refine ⟨k, P, T, X', Y', k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, TB, Tx, nz, readF, perF, leastF, odd,
    least, negblank, posblank, changed, agreeX, agreeYstrict, agreeY, prof, sim, off, ?_⟩
  intro k_le visible
  have : NeZero k := ⟨by omega⟩
  have visible' : ∀ i j, Y' i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j := by
    intro i j nz fit
    exact visible i j (by rwa [agreeY i j fit] at nz) fit
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey, baseEq, dates,
    counted, Ue, KU, UJ, JM, countE, kE, EK, EJ, EL, hH, ψ0, ψ1, eqX, eqY, stop, grids, per⟩ :=
    stop_of_anchored_profile_with_dates S Hm pre St ae e_lt k_le grid changed agreeX agreeY
      P odd least prof visible'
  refine ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey, ?_, ?_, ?_, baseEq,
    dates, counted, Ue, KU, UJ, JM, countE, kE, EK, EJ, EL, hH, ψ0, ψ1, eqX, eqY, ?_, ?_, stop,
    stop_divisor_dvd_total stop, complement_grid_iff (stop_divisor_dvd_total stop),
    grids, stop_grid_transport stop.R_old eqY grids,
    period_on_true_pairs (stop_divisor_dvd_total stop) per, ?_, ?_⟩
  · intro i j fit
    rw [← ex i j]
    exact agreeX i j fit
  · intro i j fit
    rw [← ey i j]
    exact agreeYstrict i j fit
  · intro i j fit
    rw [← ey i j]
    exact agreeY i j fit
  · intro i j fit
    rw [eqX i j (by omega), ← ex i j]
    exact agreeX i j fit
  · intro i j fit
    rw [eqY i j (by omega), ← ey i j]
    exact agreeYstrict i j fit
  · intro w hw y lower blank
    exact true_pulse_blanks (Or.inl blank)
  · intro w hw y blank upper
    exact true_pulse_blanks (Or.inr blank)

/-- The original selected-primary stop, projecting its exact-date payload. -/
theorem original_primary_stop {F B : Diagram} {n e a H m Q t D q₀ p l L : ℕ}
    {W : ℤ → HField} [NeZero L] {co : Coequal F B (n + e)}
    (pair : IsNonrotationPair F B) (data : Entry co m n Q t D q₀)
    (mn : m < n) (LD : LeadingData co m n p l W) (Hm : m + H = n)
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    {C : ZMod L → HField} (leading : Boxes.Profile (n + e) m n X Y L C)
    (L_l : L ∣ l) (qL : q₀ ∣ L) (tL : t < L)
    (reduced : L < l → L ∣ H)
    (a0 : 0 < a) (ae : a ≤ e) (er : e < H + a)
    (grid : Boxes.Grid (n + e) L (n + a) X)
    (failure : ∃ i j, i + j = n + a ∧ X i j ≠ 0 ∧ (¬L ∣ i ∨ ¬L ∣ j)) :
    ∃ (k : ℕ) (P : ZMod k → HField) (T : Strip HField L)
      (X' Y' : ℕ → ℕ → HField),
      1 < k ∧ k < L ∧ ∃ kd : k ∣ L,
      k ∣ n ∧ e < a + k ∧ T.A = n ∧ T.w = e ∧ T.σ = a ∧
      T.C = leadingSlice Y n ∧ T.B = C ∧
      T.x = (fun s => if -(a : ℤ) < s ∧ s < n then
        X ((n : ℤ) - s).toNat (s + a).toNat else 0) ∧
      T.F ≠ 0 ∧ (∀ z : ZMod L, T.F z = P (ZMod.castHom kd (ZMod k) z)) ∧
      (∀ z : ZMod L, T.F (z + k) = T.F z) ∧
      (∀ t : ℕ, (∀ z : ZMod L, T.F (z + t) = T.F z) → k ∣ t) ∧
      (∀ z, P (-(a : ZMod k) - z) = -P z) ∧
      (∀ z : ZMod k, (∀ x, P (x + z) = P x) → z = 0) ∧
      (∀ s : ℤ, -(e : ℤ) ≤ s → s ≤ -(a : ℤ) - 1 → P s = 0) ∧
      (∀ s : ℤ, 1 ≤ s → s ≤ (e : ℤ) - a → P s = 0) ∧
      Changed (ent co.xM) (ent co.turn.xM) X' Y' ∧
      (∀ i j, i + j < n + a → X' i j = X i j) ∧
      (∀ i j, i + j < n + (H + a) → Y' i j = Y i j) ∧
      (∀ i j, i + j ≤ n + e → Y' i j = Y i j) ∧
      (∀ s : ℤ, 0 < s + a → s < n →
        ¬((L : ℤ) ∣ (n : ℤ) - s ∧ (L : ℤ) ∣ s + a) → tabZ X' n a 0 s = P s) ∧
      (L ∣ H + a → X' = X ∧ Y' = Y) ∧
      (¬L ∣ H + a → ∀ s : ℤ, 0 < s + a → s < n → tabZ X' n a 0 s = P s) ∧
      (k ≤ e → (∀ i j, Y i j ≠ 0 → i + j ≤ n + e → k ∣ i ∧ k ∣ j) →
        OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y') := by
  obtain ⟨k, P, T, X', Y', k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, TB, Tx, nz, readF,
    perF, leastF, odd, least, negblank, posblank, changed, agreeX, agreeYstrict, agreeY,
    prof, sim, off, stop⟩ :=
    original_primary_stop_with_dates pair data mn LD Hm pre leading L_l qL tL reduced a0 ae er grid failure
  refine ⟨k, P, T, X', Y', k1, kL, kd, kn, e_lt, TA, Tw, Tσ, TC, TB, Tx, nz, readF,
    perF, leastF, odd, least, negblank, posblank, changed, agreeX, agreeYstrict, agreeY,
    prof, sim, off, ?_⟩
  exact fun h v => (stop h v).forget

end SkewExistenceAyb.OriginalStop
