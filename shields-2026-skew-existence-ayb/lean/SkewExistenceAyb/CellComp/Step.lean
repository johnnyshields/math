/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.Pitch
import SkewExistenceAyb.CellsSec.Bounds
import SkewExistenceAyb.Clocks.StripRows
import SkewExistenceAyb.Clocks.CenterAux
import SkewExistenceAyb.Clocks.CenterLists

/-!
# The successive steps of the largest pitch

The nonliteral case of `lem:narrow-reference` (`sec:cells`), with the leading comparison and the
positive grades of `subsec:inner-comparison` (`eq:center-rows`).

The measured lists on the opposed reading are the hypotheses `Measured`: the derivative of the
log row `i` of `P` against `Z` at the input `i + ε - v` is the list `Φ v` on the `b`-cycle, the
grade zero being the leading cycle of least period `g`, and the lists have restricted growth from
`g` to `b`.  The period motion of the companion paper then gives `g ∣ f` and `b ∣ f` for the
largest pitch `f`.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction

variable {P Z : Diagram}

/-- **Restricted growth** of the lists `Φ` from the period `g` to `b`, with the reflection centre
`ρ - ε`: at each source `u` below `b` there is a larger divisor `u'` of `b` which divides every
multiple `s` of `u` preserving the grades `0 < v < u`.  The classes on `u` are not tested when
`u ∣ ρ - ε + v`. -/
def Growth (g b ρ ε : ℕ) (Φ : ℕ → ZMod b → HField) : Prop :=
  ∀ u, g ∣ u → u ∣ b → u < b → ∃ u', u ∣ u' ∧ u < u' ∧ u' ∣ b ∧ ∀ s : ℕ, u ∣ s →
    (∀ v, 0 < v → v < u → ∀ i : ZMod b, ¬(u ∣ i.val ∧ (u : ℤ) ∣ (ρ : ℤ) - ε + v) →
      Φ v (i + s) = Φ v i) → u' ∣ s

/-- **The measured data on the opposed reading** (`eq:center-rows` and the lists before
`lem:physical-window`), on the comparison of `P` with the turn of `Z`.  `Φ v` is the list of
grade `v < b`, read on the entries `[Y]_{i, i + ε - v}` of `Y = h.turn.xM`; its grade zero is the
leading cycle `B`, of least period `g`. -/
structure Measured {M : ℕ} (h : Coequal P Z M) (g b ρ ε : ℕ) (B : ZMod g → HField)
    (Φ : ℕ → ZMod b → HField) : Prop where
  one_lt : 1 < g
  dvd : g ∣ b
  width : ε < g
  rem_lt : ρ < b
  /-- The leading cycle has least period `g`. -/
  primitive : CellsSec.Primitive B
  /-- It is odd about `ρ - ε`. -/
  odd : ∀ x, B ((((ρ : ℤ) - ε : ℤ) : ZMod g) - x) = -B x
  /-- The blank of the leading cycle. -/
  blank : ∀ i : ℕ, 1 ≤ i → i ≤ ε → B (-(i : ZMod g)) = 0
  /-- The grade zero is the leading cycle. -/
  zero : ∀ x : ZMod b, Φ 0 x = B (ZMod.castHom dvd (ZMod g) x)
  /-- **The raw upper bound** `i + ε` of the opposed log rows. -/
  reach : ∀ i, 0 < i → i < M → ∀ j : ℕ+, i + ε < (j : ℕ) →
    dh j (logRow h.left (isConnectedSkew_rotate h.right) i) = 0
  /-- The fitted lists on the proper positions, off the simultaneous `b`-pairs. -/
  lists : ∀ v < b, ∀ i, 0 < i → i < M → v ≤ i + ε → i + ε - v < M →
    ¬(b ∣ i ∧ (b : ℤ) ∣ (v : ℤ) - ε + ρ) →
    SkewExistenceAyb.ent h.turn.xM i (M - (i + ε - v)) = Φ v (i : ZMod b)
  reflect : ∀ v, 0 < v → v < b → ∀ x : ZMod b,
    Φ v ((((ρ : ℤ) - ε + v : ℤ) : ZMod b) - x) = -Φ v x
  /-- The two blank arcs of the grades below `ε`. -/
  lower : ∀ v, 0 < v → v < ε → ∀ z : ℤ,
    ((v : ℤ) - ε ≤ z ∧ z ≤ -1) ∨ ((ρ : ℤ) - ε + v < z ∧ z ≤ ρ) → Φ v z = 0

/-- The derivative of the opposed reading is that of the log row. -/
theorem turn_dQ_eq {M : ℕ} (h : Coequal P Z M) {i a : ℕ} (i0 : 0 < i) (iM : i ≤ M)
    (a0 : 0 < a) :
    SkewExistenceAyb.ent h.turn.dQ i a
      = dh ⟨a, a0⟩ (logRow h.left (isConnectedSkew_rotate h.right) i) := by
  have i1 : i < M + 1 := by omega
  by_cases aM : a ≤ M
  swap
  · have sZ : span (rotate Z) = M := h.turn.span_right
    rw [SkewExistenceAyb.ent, dite_eq_right (by omega),
      Clocks.StripRows.dh_logRow h.left (isConnectedSkew_rotate h.right) ⟨a, a0⟩ i0,
      Clocks.CenterLists.qS_high _ ⟨a, a0⟩ (show span (rotate Z) ≤ a by omega),
      Clocks.CenterLists.qS_high _ ⟨a, a0⟩ (show span P ≤ a by have := h.span_left; omega),
      sub_self]
  have a1 : a < M + 1 := by omega
  rw [ent_of_lt _ i1 a1, Clocks.CenterAux.dQ_apply h.turn ⟨i, i1⟩ ⟨a, a1⟩ a0]
  exact (Clocks.StripRows.dh_logRow h.left (isConnectedSkew_rotate h.right) ⟨a, a0⟩ i0).symm

/-- **An entry of the opposed reading through the log derivatives**, under the raw upper bound. -/
theorem turn_entry {M ε : ℕ} (h : Coequal P Z M) {i j v : ℕ} (i0 : 0 < i) (iM : i < M)
    (reach : ∀ a : ℕ+, i + ε < (a : ℕ) →
      dh a (logRow h.left (isConnectedSkew_rotate h.right) i) = 0)
    (e : j + v = i + ε) (jM : j ≤ M) :
    SkewExistenceAyb.ent h.turn.xM i (M - j)
      = ∑ t ∈ range (v + 1), SkewExistenceAyb.ent h.turn.dQ i (j + t)
          * PowerSeries.coeff t (wS h.turn.left)⁻¹ := by
  refine Clocks.CenterLists.entry_formula h.turn (by omega) jM fun a ha => ?_
  rw [turn_dQ_eq h i0 (by omega) (by omega)]
  exact reach ⟨a, by omega⟩ (show i + ε < a by omega)

/-- **The leading values of the log rows**: `∂_{h_{i+ε}} c_i = B i` on the proper positions, off
the simultaneous `b`-pairs, which are excepted only at `ρ = ε`. -/
theorem Measured.lead {M g b ρ ε : ℕ} {h : Coequal P Z M} {B : ZMod g → HField}
    {Φ : ℕ → ZMod b → HField} (D : Measured h g b ρ ε B Φ) (i : ℕ) (i0 : 0 < i)
    (iM : i + ε < M) (om : ¬(ρ = ε ∧ b ∣ i)) (j : ℕ+) (hj : (j : ℕ) = i + ε) :
    dh j (logRow h.left (isConnectedSkew_rotate h.right) i) = B (i : ZMod g) := by
  have gb : g ≤ b := Nat.le_of_dvd (by have := D.rem_lt; omega) D.dvd
  have εg := D.width
  have ρb := D.rem_lt
  have w0 : PowerSeries.coeff 0 (wS h.turn.left)⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, wS,
      map_mul]
    have one : ∀ {A : Diagram} (hA : IsConnectedSkew A),
        PowerSeries.constantCoeff (uS hA) = 1 := fun hA => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    rw [one, one, mul_one, inv_one]
  have list := D.lists 0 (by omega) i i0 (by omega) (by omega) (by omega) fun ⟨bi, d⟩ => by
    refine om ⟨?_, bi⟩
    have : (b : ℤ) ∣ (ρ : ℤ) - ε := by
      have e : (((0 : ℕ) : ℤ)) - ε + ρ = (ρ : ℤ) - ε := by push_cast; ring
      rwa [e] at d
    have z := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
    omega
  rw [D.zero, map_natCast, show i + ε - 0 = i + ε by omega,
    turn_entry h (v := 0) i0 (by omega) (D.reach i i0 (by omega)) (by omega) (by omega),
    sum_range_one, add_zero, w0, mul_one, turn_dQ_eq h i0 (by omega) (by omega)] at list
  rw [← list]
  congr 2
  exact PNat.coe_injective hj

/-- The period motion on the log rows of `P` against the turn of `Z`, at the largest pitch. -/
theorem pitch_motion {hP : IsConnectedSkew P} {hZ : IsConnectedSkew Z} {f τ J w : ℕ}
    (L : LargestPitch hP hZ f τ J w) (i : ℕ) (i0 : 0 < i) (fi : ¬ f ∣ i) (hi : i + f < J * f)
    (j j' : ℕ+) (hj : (j' : ℕ) = j + f) :
    dh j' (logRow hP (isConnectedSkew_rotate hZ) (i + f))
      = dh j (logRow hP (isConnectedSkew_rotate hZ) i) := by
  obtain ⟨χ, χ', hχ, hχ', hω, chP, chZ, per, sD, sE⟩ := L.chart
  exact Clocks.StripRows.motion Cited.pitch hP hZ hχ hχ' hω chP chZ per (sE.trans sD.symm) i i0 fi
    (sD.symm ▸ hi) j j' hj

/-- A step which preserves a list off one point preserves it. -/
private theorem step_of_ne_zero {G : Type*} [AddCommGroup G] [Finite G] (B : G → HField) (s : G)
    (h : ∀ x, x ≠ 0 → B (x + s) = B x) : ∀ x, B (x + s) = B x := by
  classical
  have := Fintype.ofFinite G
  intro x
  by_cases hx : x = 0
  swap
  · exact h x hx
  have hsum : ∑ y, (B (y + s) - B y) = 0 := by
    have e : ∑ y, B (y + s) = ∑ y, B y := Equiv.sum_comp (Equiv.addRight s) B
    rw [sum_sub_distrib, e, sub_self]
  rw [sum_eq_single 0 (fun y _ hy => by rw [h y hy, sub_self])
    (fun c => absurd (mem_univ _) c)] at hsum
  rw [hx]
  exact sub_eq_zero.1 hsum

variable {f τ J w g b ρ ε : ℕ} {h : Coequal P Z (span P)} {B : ZMod g → HField} {Φ : ℕ → ZMod b →
  HField}

/-- **The leading comparison gives `g ∣ f`.**  Off the multiples of `f` the period motion
translates the leading cycle; at the multiples the opposed log is neutral (`LargestPitch.coarse`).
`rem` is `ρ ≡ span P` modulo `g`. -/
theorem pitch_dvd_leading (M : Measured h g b ρ ε B Φ) (L : LargestPitch h.left h.right f τ J w)
    (bτ : b ≤ τ) (b0 : 0 < b) (rem : (g : ℤ) ∣ (span P : ℤ) - ρ) : g ∣ f := by
  have g1 := M.one_lt
  have εg := M.width
  have gb : g ≤ b := Nat.le_of_dvd b0 M.dvd
  have f2 := L.two_le
  have room := L.room
  have sP := L.span_eq
  have wf := L.width
  have : NeZero g := ⟨by omega⟩
  -- the translation by `f` of a position off the multiples of `f`
  have move : ∀ i, 0 < i → ¬ f ∣ i → i + ε + f < J * f →
      ¬(ρ = ε ∧ b ∣ i) → ¬(ρ = ε ∧ b ∣ i + f) →
      B ((i : ZMod g) + f) = B i := by
    intro i i0 fi fit lo hi
    have p1 : 0 < i + ε := by omega
    have p2 : 0 < i + f + ε := by omega
    have a := M.lead i i0 (by omega) lo ⟨_, p1⟩ rfl
    have c := M.lead (i + f) (by omega) (by omega) hi ⟨_, p2⟩ rfl
    have m := pitch_motion L i i0 fi (by omega) ⟨_, p1⟩ ⟨_, p2⟩ (by
      change i + f + ε = i + ε + f
      omega)
    rw [m, a, Nat.cast_add] at c
    exact c.symm
  rcases le_or_gt g f with gf | fg
  · have cyc : ∀ x : ZMod g, x ≠ 0 → ¬(ρ = ε ∧ x + (f : ZMod g) = 0) →
        B (x + f) = B x := by
      intro x x0 om
      have i0 : 0 < x.val := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
      have ig : x.val < g := ZMod.val_lt x
      have cast : ((x.val : ℕ) : ZMod g) = x := ZMod.natCast_zmod_val x
      have fi : ¬ f ∣ x.val := fun d => by
        have := Nat.le_of_dvd i0 d
        omega
      have m := move x.val i0 fi (by omega) (fun ⟨_, d⟩ => by
        have := Nat.le_of_dvd i0 d
        omega) (fun ⟨r, d⟩ => by
        refine om ⟨r, ?_⟩
        have := (ZMod.natCast_eq_zero_iff (x.val + f) g).2 (M.dvd.trans d)
        rwa [Nat.cast_add, cast] at this)
      rwa [cast] at m
    have all : ∀ x : ZMod g, B (x + f) = B x := by
      by_cases e : ρ = ε
      · refine CellsSec.step_of_centered B (fun x => ?_) (f : ZMod g) fun x x0 xs => ?_
        · have := M.odd x
          rwa [e, sub_self, Int.cast_zero, zero_sub] at this
        · exact cyc x x0 fun ⟨_, c⟩ => xs (eq_neg_of_add_eq_zero_left c)
      · exact step_of_ne_zero B _ fun x x0 => cyc x x0 fun ⟨r, _⟩ => e r
    exact (ZMod.natCast_eq_zero_iff f g).1 (M.primitive _ all)
  exfalso
  have notdvd : ¬ g ∣ f := fun d => by
    have := Nat.le_of_dvd (by omega) d
    omega
  have cycle : ClosingColumn.CapCycle g ε ((ρ : ℤ) - ε) B :=
    ⟨εg, M.odd, fun l hl => (ZMod.natCast_eq_zero_iff l g).1 (M.primitive _ hl), M.blank⟩
  have size : 2 * g + f ≤ J * f := by omega
  by_cases fdg : f ∣ g
  · have moves : ClosingColumn.Moves ε f J B := by
      intro i i0 fi fit
      refine move i i0 fi fit (fun ⟨_, d⟩ => fi (fdg.trans (M.dvd.trans d)))
        fun ⟨_, d⟩ => fi ?_
      exact (Nat.dvd_add_left dvd_rfl).1 (fdg.trans (M.dvd.trans d))
    obtain ⟨fr, ⟨m₀, hm₀⟩, -⟩ := ClosingColumn.sampled_of_moves cycle moves size fdg (by omega)
    -- the width of the chart is at most `ε`
    have wε : w ≤ ε := by
      have h1 : (f : ℤ) ∣ (span P : ℤ) - ε := by
        have h2 := (Int.natCast_dvd_natCast.2 fdg).trans rem
        have := dvd_add h2 fr
        simpa using this
      have h3 : (f : ℤ) ∣ (w : ℤ) - ε := by
        have h4 := dvd_sub h1 (dvd_mul_left (f : ℤ) J)
        have e : (span P : ℤ) - ε - J * f = (w : ℤ) - ε := by
          rw [sP]
          push_cast
          ring
        rwa [e] at h4
      have h5 : (w : ℤ) % f = (ε : ℤ) % f :=
        (Int.modEq_iff_dvd.2 h3).symm
      have h6 : w % f = ε % f := by exact_mod_cast h5
      rw [Nat.mod_eq_of_lt wf] at h6
      exact h6 ▸ Nat.mod_le ε f
    -- the cycle vanishes on the multiples of `f`
    have below : ∀ i, 0 < i → i < g → f ∣ i → B i = 0 := by
      intro i i0 ig fi
      have p1 : 0 < i + ε := by omega
      have a := M.lead i i0 (by omega) (fun ⟨_, d⟩ => by
        have := Nat.le_of_dvd i0 d
        omega) ⟨_, p1⟩ rfl
      rw [← a]
      exact L.coarse i i0 fi (by omega) _ (by change i + w ≤ i + ε; omega)
    have classes : ∀ x : ZMod g, x ≠ 0 → f ∣ x.val → B x = 0 := by
      intro x x0 fx
      have := below x.val (Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c))
        (ZMod.val_lt x) fx
      rwa [ZMod.natCast_zmod_val] at this
    have zero : B 0 = 0 := by
      have half : ∀ y : HField, y = -y → y = 0 := fun y hy => by
        have : (2 : HField) * y = 0 := by linear_combination hy
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      have o := M.odd 0
      rw [sub_zero] at o
      set r : ZMod g := (((ρ : ℤ) - ε : ℤ) : ZMod g) with hr
      by_cases r0 : r = 0
      · rw [r0] at o
        exact half _ o
      have fr' : f ∣ r.val := by
        have h1 : ((r.val : ℕ) : ℤ) = ((ρ : ℤ) - ε) % g := by
          rw [hr, ZMod.val_intCast]
        have h2 : (f : ℤ) ∣ ((ρ : ℤ) - ε) % g := by
          rw [Int.emod_def]
          exact dvd_sub fr ((Int.natCast_dvd_natCast.2 fdg).mul_right _)
        exact Int.natCast_dvd_natCast.1 (h1 ▸ h2)
      rw [classes r r0 fr'] at o
      exact neg_eq_zero.1 o.symm
    refine hm₀ ?_
    by_cases x0 : ((m₀ * f : ℕ) : ZMod g) = 0
    · rw [x0, zero]
    refine classes _ x0 ?_
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff fdg).2 (dvd_mul_left f m₀)
  by_cases e : ρ = ε
  swap
  · have moves : ClosingColumn.Moves ε f J B := fun i i0 fi fit =>
      move i i0 fi fit (fun ⟨r, _⟩ => e r) fun ⟨r, _⟩ => e r
    rcases ClosingColumn.dvd_or_dvd_of_moves cycle moves size with d | d
    · exact notdvd d
    · exact fdg d
  have odd : ∀ x, B (-x) = -B x := fun x => by
    have := M.odd x
    rwa [e, sub_self, Int.cast_zero, zero_sub] at this
  refine notdvd ((ZMod.natCast_eq_zero_iff f g).1 (M.primitive _ ?_))
  refine CellsSec.step_of_centered B odd (f : ZMod g) fun x x0 xs => ?_
  have xs' : x + (f : ZMod g) ≠ 0 := fun c => xs (eq_neg_of_add_eq_zero_left c)
  -- the step at a representative off the multiples of `f`
  have at_rep : ∀ i, ¬ f ∣ i → i + ε + f < J * f → (i : ZMod g) ≠ 0 →
      (i : ZMod g) + f ≠ 0 → B ((i : ZMod g) + f) = B i := by
    intro i fi fit n0 n1
    refine move i (Nat.pos_of_ne_zero fun c => fi (c ▸ dvd_zero f)) fi fit
      (fun ⟨_, d⟩ => n0 ((ZMod.natCast_eq_zero_iff i g).2 (M.dvd.trans d)))
      fun ⟨_, d⟩ => n1 ?_
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff (i + f) g).2 (M.dvd.trans d)
  have εg := M.width
  set a := x.val with ha
  have ag : a < g := ZMod.val_lt x
  have castx : (a : ZMod g) = x := ZMod.natCast_zmod_val x
  by_cases fa : f ∣ a
  swap
  · have := at_rep a fa (by omega) (by rwa [castx]) (by rwa [castx])
    rwa [castx] at this
  set y := (-x - (f : ZMod g)).val with hy
  have yg : y < g := ZMod.val_lt _
  have casty : (y : ZMod g) = -x - (f : ZMod g) := ZMod.natCast_zmod_val _
  by_cases fy : f ∣ y
  swap
  · have := at_rep y fy (by omega)
      (by
        rw [casty]
        intro c
        exact xs' (by rw [← neg_eq_zero, neg_add, ← sub_eq_add_neg, c]))
      (by rw [casty, sub_add_cancel]; exact neg_ne_zero.2 x0)
    rw [casty, sub_add_cancel, odd, show -x - (f : ZMod g) = -(x + f) by ring, odd] at this
    exact (neg_inj.1 this).symm
  -- both are multiples of `f`: then `f ∣ 2 g` and `x = -f / 2`
  have key : (g : ℤ) ∣ (a : ℤ) + y + f := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [castx, casty]
    ring
  have a0 : 0 < a := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
  have two : a + y + f = 2 * g := by
    obtain ⟨k, hk⟩ := key
    have k0 : 0 < k := by
      by_contra c
      have : (g : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      omega
    have k3 : k < 3 := by
      by_contra c
      have : (g : ℤ) * 3 ≤ g * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exfalso
      rw [mul_one] at hk
      have : f ∣ g := by
        have e1 : a + y + f = g := by exact_mod_cast hk
        exact e1 ▸ dvd_add (dvd_add fa fy) dvd_rfl
      exact fdg this
    · have : ((a + y + f : ℕ) : ℤ) = ((2 * g : ℕ) : ℤ) := by
        push_cast
        rw [hk]
        ring
      exact_mod_cast this
  have f2g : f ∣ 2 * g := two ▸ dvd_add (dvd_add fa fy) dvd_rfl
  obtain ⟨n, hn⟩ := f2g
  have feven : 2 ∣ f := by
    rcases Nat.even_or_odd f with ev | od
    · exact ev.two_dvd
    · have : f ∣ g := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.2 od) ⟨n, hn⟩)
      exact absurd this fdg
  obtain ⟨q, hq⟩ := feven
  have gq : g = q * n := by
    rw [hq, mul_assoc] at hn
    exact Nat.eq_of_mul_eq_mul_left two_pos hn
  obtain ⟨k, hk⟩ := fa
  have aq : a + q = g := by
    have nodd : ¬ 2 ∣ n := fun ⟨m, hm⟩ => fdg ⟨m, by rw [gq, hm, hq]; ring⟩
    have low : 2 * k < n := by
      have : f * (2 * k) < f * n := by
        rw [← hn, show f * (2 * k) = 2 * (f * k) by ring, ← hk]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have high : n < 2 * k + 2 := by
      have : f * n < f * (2 * k + 2) := by
        rw [← hn, show f * (2 * k + 2) = 2 * (f * k) + 2 * f by ring, ← hk]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have nk : n = 2 * k + 1 := by omega
    rw [gq, nk, hk, hq]
    ring
  have xq : x = -(q : ZMod g) := by
    rw [← castx]
    have : ((a + q : ℕ) : ZMod g) = 0 := by rw [aq, ZMod.natCast_self]
    rw [Nat.cast_add] at this
    exact eq_neg_of_add_eq_zero_left this
  have xf : x + (f : ZMod g) = q := by
    rw [xq, hq]
    push_cast
    ring
  rcases le_or_gt q ε with qε | εq
  · have q1 : 1 ≤ q := by omega
    have z : B (-(q : ZMod g)) = 0 := M.blank q q1 qε
    have z' : B (q : ZMod g) = 0 := by
      have := odd (q : ZMod g)
      rw [z] at this
      exact neg_eq_zero.1 this.symm
    rw [xf, z', xq, z]
  · have fag : ¬ f ∣ a + g := fun d => fdg ((Nat.dvd_add_right ⟨k, hk⟩).1 d)
    have c : ((a + g : ℕ) : ZMod g) = x := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, castx]
    have := at_rep (a + g) fag (by omega) (by rwa [c]) (by rwa [c])
    rwa [c] at this

/-- **The positive grades at a source `u` dividing `f`**: the lists are preserved by the step `f`
on every class tested at `u`. -/
theorem pitch_lists (M : Measured h g b ρ ε B Φ) (L : LargestPitch h.left h.right f τ J w)
    (bτ : b ≤ τ) {u : ℕ} (ub : u ∣ b) (uf : u ∣ f) (ltb : u < b) (v : ℕ) (v0 : 0 < v)
    (vu : v < u) (i : ZMod b) (tested : ¬(u ∣ i.val ∧ (u : ℤ) ∣ (ρ : ℤ) - ε + v)) :
    Φ v (i + f) = Φ v i := by
  have b0 : 0 < b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have f2 := L.two_le
  have room := L.room
  have sP := L.span_eq
  have gb : g ≤ b := Nat.le_of_dvd b0 M.dvd
  have εg := M.width
  -- the translation on the classes off `u`
  have off : ∀ y : ZMod b, ¬ u ∣ y.val → Φ v (y + f) = Φ v y := by
    intro y uy
    set k := v + 1 + (y - (v + 1 : ℕ)).val with hk
    have kb : (y - (v + 1 : ℕ)).val < b := ZMod.val_lt _
    have cast : (k : ZMod b) = y := by
      rw [hk, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have vk : v < k := by omega
    have kv : k ≤ v + b := by omega
    clear_value k
    have uk : ¬ u ∣ k := by
      intro d
      apply uy
      rw [← cast, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff ub).2 d
    have fk : ¬ f ∣ k := fun d => uk (uf.trans d)
    have ukf : ¬ u ∣ k + f := fun d => uk ((Nat.dvd_add_left uf).1 d)
    have a := M.lists v (by omega) k (by omega) (by omega) (by omega) (by omega)
      fun d => uk (ub.trans d.1)
    have c := M.lists v (by omega) (k + f) (by omega) (by omega) (by omega) (by omega)
      fun d => ukf (ub.trans d.1)
    have shift : SkewExistenceAyb.ent h.turn.xM (k + f) (span P - (k + f + ε - v))
        = SkewExistenceAyb.ent h.turn.xM k (span P - (k + ε - v)) := by
      rw [turn_entry h (v := v) (by omega) (by omega) (M.reach (k + f) (by omega) (by omega))
          (by omega) (by omega),
        turn_entry h (v := v) (by omega) (by omega) (M.reach k (by omega) (by omega))
          (by omega) (by omega)]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_range] at ht
      congr 1
      rw [turn_dQ_eq h (i := k + f) (by omega) (by omega) (by omega),
        turn_dQ_eq h (i := k) (by omega) (by omega) (by omega)]
      exact pitch_motion L k (by omega) fk (by omega) _ _ (by
        change k + f + ε - v + t = k + ε - v + t + f
        omega)
    rw [shift, a, Nat.cast_add, cast] at c
    exact c.symm
  by_cases ui : u ∣ i.val
  swap
  · exact off i ui
  have um : ¬ (u : ℤ) ∣ (ρ : ℤ) - ε + v := fun d => tested ⟨ui, d⟩
  have : NeZero u := ⟨by rintro rfl; omega⟩
  set c : ZMod b := (((ρ : ℤ) - ε + v : ℤ) : ZMod b) with hc
  -- the classes on `u`, read in `ZMod u`
  set π := ZMod.castHom ub (ZMod u) with hπ
  have on : ∀ y : ZMod b, u ∣ y.val ↔ π y = 0 := by
    intro y
    rw [hπ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  have πc : π c ≠ 0 := by
    rw [hc, map_intCast]
    exact fun h => um ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  have πf : π (f : ZMod b) = 0 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 uf
  have πi : π i = 0 := (on i).1 ui
  have uy : ¬ u ∣ (c - (i + f)).val := by
    rw [on, map_sub, map_add, πi, πf, add_zero, sub_zero]
    exact πc
  have step := off _ uy
  rw [show c - (i + f) + f = c - i by ring] at step
  have r1 := M.reflect v v0 (by omega) i
  have r2 := M.reflect v v0 (by omega) (i + f)
  rw [← hc] at r1 r2
  rw [r1, r2] at step
  exact (neg_inj.1 step).symm

/-- **`b ∣ f`**, by restricted growth from `g ∣ f`. -/
theorem pitch_dvd_step (M : Measured h g b ρ ε B Φ) (grow : Growth g b ρ ε Φ)
    (L : LargestPitch h.left h.right f τ J w) (bτ : b ≤ τ) (b0 : 0 < b)
    (rem : (g : ℤ) ∣ (span P : ℤ) - ρ) : b ∣ f := by
  have step : ∀ n u, b - u = n → g ∣ u → u ∣ b → u ∣ f → b ∣ f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hn gu ub uf
      rcases (Nat.le_of_dvd b0 ub).lt_or_eq with lt | rfl
      swap
      · exact uf
      obtain ⟨u', uu, ult, u'b, next⟩ := grow u gu ub lt
      have u'f : u' ∣ f := next f uf fun v v0 vu i t =>
        pitch_lists M L bτ ub uf lt v v0 vu i t
      have := Nat.le_of_dvd b0 u'b
      exact ih (b - u') (by omega) u' rfl (gu.trans uu) u'b u'f
  exact step _ g rfl dvd_rfl M.dvd (pitch_dvd_leading M L bτ b0 rem)

/-- **`lem:narrow-reference`, the nonliteral case `P ≠ Z`.**  Under `thm:first-mark` below the
induction span and the measured data on the opposed reading, the two forward words of a
nonliteral coequal pair have a common template at `b`.  The bounds of `lem:center-reading` at a
pitch above `b` are the hypothesis `center`. -/
theorem narrow_nonliteral {l : ℕ} (h : Coequal P Z l) (ne : ¬ IsTranslate P Z) {N : ℕ}
    (hN : l < N) (first : FirstMarkBelow N) (agree : ∀ i < b, uA h.left i = uA h.right i)
    (M : Measured h g b ρ ε B Φ) (grow : Growth g b ρ ε Φ) (b0 : 0 < b)
    (rem : (g : ℤ) ∣ (l : ℤ) - ρ)
    (center : ∀ f, b ∣ f → b < f → 3 * f ≤ l → CommonTemplate f P Z →
      ∃ lo up : Label → ℕ → ℤ, CellsSec.TwoFree b lo up ∧ CellsSec.Obeys b lo up P ∧
        CellsSec.Obeys b lo up Z) :
    CommonTemplate b P Z ∧ ∃ f τ J w, b ≤ τ ∧ b ∣ f ∧ LargestPitch h.left h.right f τ J w := by
  have e := h.span_left
  subst e
  have hP := h.left
  have hZ := h.right
  have co := h.schur
  have gb : g ≤ b := Nat.le_of_dvd b0 M.dvd
  -- a nonzero leading value before `g`
  have long : 2 * b ≤ span P := by
    obtain ⟨D, m, Q, D0, below, differ, -⟩ :=
      Coequal.pivot_unconditional (F := P) (G := Z) (N := span P) ⟨hP, hZ, co, rfl⟩ ne
    have half : 2 * D < span P := eq_half hP hZ co ne D0 below differ
    have : b ≤ D := by
      by_contra h
      exact differ (agree D (by omega))
    omega
  have opposed : ∃ i < g, uA (isConnectedSkew_rotate hZ) i ≠ uA hP i := by
    have g1 := M.one_lt
    have εg := M.width
    have : NeZero g := ⟨by omega⟩
    have nz : B ≠ 0 := by
      intro c
      have h1 := M.primitive 1 fun x => by rw [c]; rfl
      have : Fact (1 < g) := ⟨g1⟩
      exact one_ne_zero h1
    obtain ⟨i, i0, ig, hi⟩ := exists_ne_zero_pos M.odd nz
    by_contra hcon
    push Not at hcon
    have p1 : 0 < i + ε := by omega
    have a := M.lead i i0 (by omega) (fun ⟨_, d⟩ => by
      have := Nat.le_of_dvd i0 d
      omega) ⟨_, p1⟩ rfl
    refine hi ?_
    rw [← a, logRow_eq_zero hP (isConnectedSkew_rotate hZ) (fun j hj => hcon j (by omega))]
    exact SkewExistenceAyb.dh_zero _
  obtain ⟨f, τ, J, w, -, L⟩ := largest_pitch hP hZ co ne hN first (g := g)
    (fun i hi => agree i (by omega)) opposed
  have bτ : b ≤ τ := by
    by_contra h
    exact L.differ (agree τ (by omega))
  have bf := pitch_dvd_step M grow L bτ b0 rem
  refine ⟨?_, f, τ, J, w, bτ, bf, L⟩
  rcases (Nat.le_of_dvd (by have := L.two_le; omega) bf).lt_or_eq with lt | rfl
  swap
  · exact L.template
  have three : 3 * f ≤ span P := by
    have : 3 * f ≤ J * f := Nat.mul_le_mul_right f L.outer
    have := L.span_eq
    omega
  obtain ⟨lo, up, free, oP, oZ⟩ := center f bf lt three L.template
  exact CellsSec.commonTemplate_of_obeys (coequal_invariants hP hZ co).1 free oP oZ

end SkewExistenceAyb.CellComp
