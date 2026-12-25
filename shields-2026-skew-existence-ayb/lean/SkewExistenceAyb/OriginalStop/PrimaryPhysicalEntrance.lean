/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.OriginalPrimaryStop
import SkewExistenceAyb.Terminal.Sizes
import SkewExistenceAyb.History.Growth
import SkewExistenceAyb.FirstGrid.PostRows
import SkewExistenceAyb.Cases.NegativeGrowth

/-!
# The original physical entrance

The actual final substitution `ψ` supplies the zero band. The cyclic
restricted-growth input is kept tied to the actual live table, and genuine
physical lag and head-price inputs are not invented from that band.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers SkewExistenceAyb.Caps PowerSeries

/-- The same final `ψ` from the stop has the entire zero band, including
coefficients whose total is beyond the original span. -/
theorem original_zero_band_psi {F B : Diagram} {n e a H Q L p k q₀ : ℕ}
    {co : Coequal F B (n + e)} {X Y X' Y' : ℕ → ℕ → HField}
    (stop : OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y') :
    ∃ (ψ : PowerSeries HField) (K J E : ℕ),
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧ E ∣ K ∧ E ∣ J ∧ E ∣ n ∧
      (∀ r < J, ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
        E ∣ i ∧ E ∣ j) ∧
      (∀ b, 0 < b → b ∣ E → ∀ i j, n < i + j → i + j < n + b →
        substXY ψ (ent co.turn.xM) i j = 0) ∧
      (∀ w < E, ∀ y : ℤ,
        ¬((E : ℤ) ∣ (n : ℤ) - y ∧ (E : ℤ) ∣ y + a + w) → -(e : ℤ) ≤ y →
        y + E + a + w ≤ n + e → y ≠ n → y + E ≠ n → y + a + w ≠ 0 →
        y + E + a + w ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a w (y + E) = tabZ (substXY ψ (ent co.xM)) n a w y) := by
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey,
    oldX, oldY, visY, baseEq, counted, Ue, KU, UJ, JM, countE, kE, EK, EJ, EL, hH,
    ψ0, ψ1, eqX, eqY, preX, preY, data, En, Ecomp, gridφ, gridψ, per, lower, upper⟩ := stop
  have E0 : 0 < E := data.q_pos
  have J0 : 0 < J := by omega
  have EJle : E ≤ J := Nat.le_of_dvd J0 EJ
  refine ⟨ψ, K, J, E, ψ0, ψ1, EK, EJ, En, gridψ, ?_, per⟩
  intro b b0 bE i j low high
  have b_le : b ≤ E := Nat.le_of_dvd E0 bE
  have fitGrid : ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → n ≤ i + j → i + j < n + J →
      E ∣ i ∧ E ∣ j := by
    intro i j ne nle sum
    let r := i + j - n
    have rJ : r < J := by dsimp [r]; omega
    exact gridψ r rJ i j ne (by dsimp [r]; omega)
  exact Terminal.original_zero_band fitGrid En b_le EJle low high

/-- A real `E`-cycle table with the actual admitted values: the omitted class
is excluded only at a simultaneous pair; no value is asserted there. -/
def ActualStopCycles (X : ℕ → ℕ → HField) (n e a E : ℕ)
    (cycles : ℕ → ZMod E → HField) : Prop :=
  ∀ v < E, ∀ y : ℤ, -(e : ℤ) ≤ y → y + a + v ≤ n + e →
    y ≠ n → y + a + v ≠ 0 →
    ¬((E : ℤ) ∣ (n : ℤ) - y ∧ (E : ℤ) ∣ y + a + v) →
    cycles v y = tabZ X n a v y

/-- Restricted growth on actual `E`-cycles stops at `b | E`. A positive step
omits the zero class exactly when it divides the corresponding total. -/
theorem restricted_growth_on_actual_cycles {a E d : ℕ}
    (d0 : 0 < d) (E0 : 0 < E) (dE : d ∣ E)
    (cycles : ℕ → ZMod E → HField) :
    ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ E ∧
      History.Stable (fun v x => cycles v (x : ZMod E)) (a : ℤ) b ∧
      ∀ q, 0 < q → d ∣ q → History.Closed (fun v x => cycles v (x : ZMod E)) (a : ℤ) q → b ∣ q := by
  have period : ∀ (v : ℕ) (x : ℤ), cycles v ((x + E : ℤ) : ZMod E) = cycles v x := by
    intro v x
    simp
  obtain ⟨b, b0, db, stable, least⟩ :=
    History.exists_stopped_step (Y := fun v x => cycles v (x : ZMod E))
      (n := (a : ℤ)) d0 E0 dE (fun v x => period v x)
  have bE : b ∣ E := least E E0 dE (History.closed_of_period (fun v x => period v x))
  exact ⟨b, b0, db, bE, stable, least⟩

/-- The admission condition of the growth on output coordinates is exactly
the single omitted zero class at `b ∣ a+v`. -/
theorem output_admitted_iff {a b v : ℕ} {x : ℤ} :
    History.Admitted (a : ℤ) b v x ↔
      ¬((b : ℤ) ∣ x ∧ (b : ℤ) ∣ (a : ℤ) + v) := by
  unfold History.Admitted
  constructor
  · intro h ⟨bx, bv⟩
    exact h ⟨bx, dvd_sub bv bx⟩
  · intro h ⟨bx, bt⟩
    exact h ⟨bx, by simpa using dvd_add bt bx⟩

/-- In the fitting window, simultaneous `E`-pairs descend to the single
omitted output class of every divisor `b | E`. -/
theorem omitted_E_pair_descends {E b n a v : ℕ} (bn : b ∣ n) (bE : b ∣ E)
    {y : ℤ} (pair : (E : ℤ) ∣ (n : ℤ) - y ∧ (E : ℤ) ∣ y + a + v) :
    (b : ℤ) ∣ y ∧ b ∣ a + v := by
  have bZ : (b : ℤ) ∣ E := Int.natCast_dvd_natCast.2 bE
  have by' : (b : ℤ) ∣ (n : ℤ) - y := bZ.trans pair.1
  have dy : (b : ℤ) ∣ y := (complement_grid_iff bn y).1 by'
  have cost : (b : ℤ) ∣ (a + v : ℕ) := by
    have := dvd_sub (bZ.trans pair.2) dy
    convert this using 1
    push_cast
    ring
  exact ⟨dy, Int.natCast_dvd_natCast.1 cost⟩

/-- The stop's exceptional-class condition in output coordinates. -/
def OutputAdmitted (a b v : ℕ) (x : ℤ) : Prop :=
  ¬((b : ℤ) ∣ x ∧ b ∣ a + v)

/-- A periodic table constructed on actual `E`-cycles gives the precise
restricted-growth step and retains all genuine fitted entries. -/
theorem actual_cycles_growth {X : ℕ → ℕ → HField} {n e a E d : ℕ}
    (d0 : 0 < d) (E0 : 0 < E) (dE : d ∣ E)
    (cycles : ℕ → ZMod E → HField) (actual : ActualStopCycles X n e a E cycles) :
    ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ E ∧
      History.Stable (fun v x => cycles v (x : ZMod E)) (a : ℤ) b ∧
      (∀ q, 0 < q → d ∣ q → History.Closed (fun v x => cycles v (x : ZMod E)) (a : ℤ) q → b ∣ q) ∧
      ActualStopCycles X n e a E cycles := by
  obtain ⟨b, b0, db, bE, stable, least⟩ := restricted_growth_on_actual_cycles d0 E0 dE cycles
  exact ⟨b, b0, db, bE, stable, least, actual⟩

/-- The genuine turned lag is a physical input; it is not inferred from
the diagonal support alone. -/
structure TurnedLagInput {F B : Diagram} {N : ℕ} (co : Coequal F B N) (t : ℕ) : Prop where
  low : ∀ i < t, uA co.turn.left i = uA co.turn.right i
  active : uA co.turn.left t ≠ uA co.turn.right t

/-- In the short-width branch the genuine lag, the actual leading pivot and the
same-`ψ` zero band furnish the exact `ShortStep` lag-price input through `b-1`.
The two actual heads are then produced by `ShortStep.unions`, not assumed. -/
theorem short_step_of_actual_band {F B : Diagram} {n e m Q t D q₀ E J b : ℕ}
    {co : Coequal F B (n + e)} (data : Entry co m n Q t D q₀)
    {ψ : PowerSeries HField} (ψ0 : constantCoeff ψ = 0) (ψ1 : coeff 1 ψ = 1)
    (lag : TurnedLagInput co t)
    (grid : ∀ r < J, ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → i + j ≤ n + r →
      E ∣ i ∧ E ∣ j)
    (J0 : 0 < J) (E0 : 0 < E) (EJ : E ≤ J) (bE : b ∣ E) (eb : e < b) :
    FirstGrid.ShortStep co.turn ψ t e b (b - 1) := by
  have rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0 :=
    fun i j ij => data.vY i j (by have := data.nN; omega) (by have := data.nN; omega) ij
  have t0 : 0 < t := by
    by_contra nt
    have z : t = 0 := by omega
    apply data.activeY
    rw [z, Nat.sub_zero, co.turn.ent_skew, (ent_axis co n).2, neg_zero]
  have tn : t ≤ n := by
    by_contra h
    apply data.activeY
    rw [Nat.sub_eq_zero_of_le (by omega), (ent_axis co t).2]
  have pivot : substXY ψ (ent co.turn.xM) t (n - t) ≠ 0 := by
    rw [substXY_diag ψ0 ψ1 rawY (by omega)]
    exact data.activeY
  have dt : E ∣ t := (grid 0 J0 t (n - t) pivot (by omega)).1
  have bt : b ∣ t := bE.trans dt
  have b0 : 0 < b := by omega
  have btle : b ≤ t := Nat.le_of_dvd t0 bt
  have En : E ∣ n := by
    have d := grid 0 J0 t (n - t) pivot (by omega)
    have := dvd_add d.1 d.2
    rwa [Nat.add_sub_cancel' tn] at this
  have b_le_E : b ≤ E := Nat.le_of_dvd E0 bE
  refine ⟨lag.low, lag.active, ψ0, ψ1, by omega, by omega, btle, bt, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro i j low
    exact substXY_low ψ rawY i j (by omega)
  · intro i j total ne
    exact bE.trans (grid 0 J0 i j ne (by omega)).1
  · intro g i j g0 ge sum
    apply Terminal.original_zero_band ?_ En b_le_E EJ (u := i) (v := j) (by omega) (by omega)
    intro x y nz nle fit
    let r := x + y - n
    exact grid r (by dsimp [r]; omega) x y nz (by dsimp [r]; omega)
  · simpa only [show n + e - (t + e) = n - t by omega] using pivot

/-- `eq:original-zero-band` supplies the short-window lag marker tests on the
same `ψ`. The actual turned lag is explicitly supplied, not manufactured. -/
theorem short_step_from_stop {F B : Diagram} {n e a H m Q t D q₀ L p k : ℕ}
    {co : Coequal F B (n + e)} (data : Entry co m n Q t D q₀)
    {X Y X' Y' : ℕ → ℕ → HField}
    (stop : OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y')
    (lag : TurnedLagInput co t) :
    ∃ (ψ : PowerSeries HField) (K J E : ℕ), constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      E ∣ K ∧ E ∣ J ∧ E ∣ n ∧
      (∀ b, 0 < b → b ∣ E → ∀ i j, n < i + j → i + j < n + b →
        substXY ψ (ent co.turn.xM) i j = 0) ∧
      (∀ b, b ∣ E → e < b → FirstGrid.ShortStep co.turn ψ t e b (b - 1)) := by
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey,
    oldX, oldY, visY, baseEq, counted, Ue, KU, UJ, JM, countE, kE, EK, EJ, EL, hH,
    ψ0, ψ1, eqX, eqY, preX, preY, dataStop, En, Ecomp, gridφ, gridψ, per, lower, upper⟩ := stop
  have E0 : 0 < E := dataStop.q_pos
  have J0 : 0 < J := by omega
  have EJle : E ≤ J := Nat.le_of_dvd J0 EJ
  have allGrid : ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → n ≤ i + j → i + j < n + J →
      E ∣ i ∧ E ∣ j := by
    intro i j nz low high
    let r := i + j - n
    exact gridψ r (by dsimp [r]; omega) i j nz (by dsimp [r]; omega)
  refine ⟨ψ, K, J, E, ψ0, ψ1, EK, EJ, En, ?_, ?_⟩
  · intro b b0 bE i j low high
    exact Terminal.original_zero_band allGrid En (Nat.le_of_dvd E0 bE) EJle low high
  · intro b bE eb
    exact short_step_of_actual_band data ψ0 ψ1 lag gridψ J0 E0 EJle bE eb

/-- The two actual heads obtained from the genuine turned lag and the short
zero band, on the very same final `ψ`. -/
theorem short_head_unions_from_stop {F B : Diagram} {n e a H m Q t D q₀ L p k : ℕ}
    {co : Coequal F B (n + e)} (data : Entry co m n Q t D q₀)
    {X Y X' Y' : ℕ → ℕ → HField}
    (stop : OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y')
    (lag : TurnedLagInput co t) :
    ∃ (ψ : PowerSeries HField) (K J E : ℕ), E ∣ K ∧ E ∣ J ∧ E ∣ n ∧
      ∀ b, b ∣ E → e < b →
        FirstGrid.ShortStep co.turn ψ t e b (b - 1) ∧
        (∀ r, 2 ≤ r → r ≤ b → coeff r ψ = 0) ∧
        (labels F t e ∪ labels (rotate B) t e = labels F 0 e ∧
         labels F t e ∩ labels (rotate B) t e = labels F (n + e - e) e ∧
         labels F (n + e - (t + e)) e ∪ labels (rotate B) (n + e - (t + e)) e = labels F 0 e ∧
         labels F (n + e - (t + e)) e ∩ labels (rotate B) (n + e - (t + e)) e = labels F (n + e - e) e ∧
         labels F (n + e - (t + e)) e = labels (rotate B) t e ∧
         labels (rotate B) (n + e - (t + e)) e = labels F t e) := by
  obtain ⟨ψ, K, J, E, ψ0, ψ1, EK, EJ, En, band, steps⟩ := short_step_from_stop data stop lag
  refine ⟨ψ, K, J, E, EK, EJ, En, fun b bE eb => ?_⟩
  have step := steps b bE eb
  refine ⟨step, ?_, step.unions⟩
  intro r r0 rb
  exact step.rows.1 r r0 (by omega)

/-- The genuine fitted lists at the stopped modulus admit restricted growth
whenever the `E`-period has been supplied on the entire physical window. -/
theorem restricted_growth_fitted {X : ℕ → ℕ → HField} {n a E d : ℕ}
    (E0 : 0 < E) (room : 2 * E ≤ n) (dE : d ∣ E)
    (top : Induction.Stable X n a E) :
    ∃ b, d ∣ b ∧ b ∣ E ∧ Induction.Stable X n a b ∧
      ∀ b', d ∣ b' → b' ∣ E → Induction.Stable X n a b' → b ∣ b' :=
  Induction.exists_stable_step E0 room top dE

/-- A physical window head is not inferred merely from the cyclic period:
the raw turned lag is retained as an explicit physical input. -/
theorem short_step_actual_heads {F B : Diagram} {n e a H m Q t D q₀ L p k : ℕ}
    {co : Coequal F B (n + e)} (data : Entry co m n Q t D q₀)
    {X Y X' Y' : ℕ → ℕ → HField}
    (stop : OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y')
    (lag : TurnedLagInput co t) :
    ∃ (ψ : PowerSeries HField) (K J E : ℕ), E ∣ K ∧ E ∣ J ∧ E ∣ n ∧
      ∀ b, b ∣ E → e < b →
        FirstGrid.ShortStep co.turn ψ t e b (b - 1) ∧
        (∀ r, 2 ≤ r → r ≤ b → coeff r ψ = 0) := by
  obtain ⟨ψ, K, J, E, ψ0, ψ1, EK, EJ, En, band, steps⟩ := short_step_from_stop data stop lag
  refine ⟨ψ, K, J, E, EK, EJ, En, fun b bE eb => ?_⟩
  have step := steps b bE eb
  exact ⟨step, fun r r0 rb => step.rows.1 r r0 (by omega)⟩

/-- The numerical part of `eq:original-zero-band` supplied by the same stop:
every growth divisor of `E` divides both `K` and the original base `q₀`. -/
theorem stop_base_divisibility {F B : Diagram} {n e a H Q L p k q₀ : ℕ}
    {co : Coequal F B (n + e)} {X Y X' Y' : ℕ → ℕ → HField}
    (stop : OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y') :
    ∃ (ψ : PowerSeries HField) (K J E : ℕ),
      E ∣ K ∧ K ∣ q₀ ∧ E ∣ J ∧ E ∣ n ∧ E ∣ H ∧ E ∣ L ∧
      (∀ b, b ∣ E → b ∣ K ∧ b ∣ q₀ ∧ b ∣ J ∧ b ∣ n ∧ b ∣ H ∧ b ∣ L) ∧
      (∀ b, 0 < b → b ∣ E → ∀ i j, n < i + j → i + j < n + b →
        substXY ψ (ent co.turn.xM) i j = 0) := by
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey,
    oldX, oldY, visY, baseEq, counted, Ue, KU, UJ, JM, countE, kE, EK, EJ, EL, hH,
    ψ0, ψ1, eqX, eqY, preX, preY, dataStop, En, Ecomp, gridφ, gridψ, per, lower, upper⟩ := stop
  have KB : K ∣ BB := counted ▸ stopDivisor_dvd ..
  have Kq : K ∣ q₀ := baseEq ▸ KB
  have EH : E ∣ H := hH ▸ dvd_mul_right E h'
  have EL' : E ∣ L := by rw [hL, ← EL]; exact dvd_mul_right E ℓ'
  have E0 : 0 < E := dataStop.q_pos
  have J0 : 0 < J := by omega
  have EJle : E ≤ J := Nat.le_of_dvd J0 EJ
  have allGrid : ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → n ≤ i + j → i + j < n + J →
      E ∣ i ∧ E ∣ j := by
    intro i j nz low high
    let r := i + j - n
    exact gridψ r (by dsimp [r]; omega) i j nz (by dsimp [r]; omega)
  refine ⟨ψ, K, J, E, EK, Kq, EJ, En, EH, EL', ?_, ?_⟩
  · intro b bE
    exact ⟨bE.trans EK, bE.trans (EK.trans Kq), bE.trans EJ, bE.trans En, bE.trans EH, bE.trans EL'⟩
  · intro b b0 bE i j low high
    exact Terminal.original_zero_band allGrid En (Nat.le_of_dvd E0 bE) EJle low high

/-- The numerical zero band and restricted-growth adapter are on the very
same stop substitution. The actual fitted cycle remains an explicit input. -/
theorem physical_entrance_from_stop {F B : Diagram} {n e a H Q L p k q₀ : ℕ}
    {co : Coequal F B (n + e)} {X Y X' Y' : ℕ → ℕ → HField}
    (k0 : 0 < k) (stop : OriginalStopPayload n e a H Q L p k q₀ co X Y X' Y') :
    ∃ (ψ : PowerSeries HField) (K J E : ℕ), 0 < E ∧ k ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E ∣ n ∧
      (∀ b, 0 < b → b ∣ E → ∀ i j, n < i + j → i + j < n + b →
        substXY ψ (ent co.turn.xM) i j = 0) ∧
      (∀ cycles : ℕ → ZMod E → HField,
        ActualStopCycles (substXY ψ (ent co.xM)) n e a E cycles →
        ∃ b, 0 < b ∧ k ∣ b ∧ b ∣ E ∧
          History.Stable (fun v x => cycles v (x : ZMod E)) (a : ℤ) b ∧
          (∀ q, 0 < q → k ∣ q →
            History.Closed (fun v x => cycles v (x : ZMod E)) (a : ℤ) q → b ∣ q) ∧
          ActualStopCycles (substXY ψ (ent co.xM)) n e a E cycles) := by
  obtain ⟨ℓ, kk, hL, hp, φ, BB, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, ex, ey,
    oldX, oldY, visY, baseEq, counted, Ue, KU, UJ, JM, countE, kE, EK, EJ, EL, hH,
    ψ0, ψ1, eqX, eqY, preX, preY, dataStop, En, Ecomp, gridφ, gridψ, per, lower, upper⟩ := stop
  have E0 : 0 < E := dataStop.q_pos
  have J0 : 0 < J := by omega
  have EJle : E ≤ J := Nat.le_of_dvd J0 EJ
  have allGrid : ∀ i j, substXY ψ (ent co.turn.xM) i j ≠ 0 → n ≤ i + j → i + j < n + J →
      E ∣ i ∧ E ∣ j := by
    intro i j nz low high
    let r := i + j - n
    exact gridψ r (by dsimp [r]; omega) i j nz (by dsimp [r]; omega)
  refine ⟨ψ, K, J, E, E0, kE, EK, EJ, En, ?_, ?_⟩
  · intro b b0 bE i j low high
    exact Terminal.original_zero_band allGrid En (Nat.le_of_dvd E0 bE) EJle low high
  · intro cycles actual
    exact actual_cycles_growth k0 E0 kE cycles actual

end SkewExistenceAyb.OriginalStop
